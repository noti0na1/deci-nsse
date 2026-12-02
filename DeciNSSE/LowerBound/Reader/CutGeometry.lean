import DeciNSSE.LowerBound.Reader.Controller

/-! # Packet positions, cut paint, and field-cut admissions

## Main declarations

- `Controller.render_of_final`: recovers the packets of any target word.
- `Controller.Paint`, `Controller.paint_run`: tracks copy, field, and color along live runs.
- `FieldCut`, `FieldCut.cover`, `FieldCut.pair_iff`: locates every nonterminal cut in a
  packet sequence and characterizes admitted cut pairs.
-/

namespace DeciNSSE.LowerBound

namespace Controller

variable {D : Type*} [DecidableEq D] (I : Square D)

/-- Completing the last master reaches the final control `none`; any earlier master advances to
the probes of the next copy. -/
def afterMaster (j : ℕ) : Control D :=
  if j = 2 * I.p then none else beginPhase D (j + 1) false

/-- In a live control the payload slot belongs to the probe traversal. -/
def WellPhased : Control D → Prop
  | none => True
  | some r => r.slot = 2 * I.p + 2 → r.master = false

private theorem step_spec {r : Registers D} {q : Control D} {a : Letter D}
    (phase : WellPhased I (some r)) (h : tokenStep I (some r) a = some q) :
    WellPhased I q ∧
    match a with
    | .data x => ∃ v, q = some v ∧ v.copy = r.copy ∧ v.master = r.master ∧
        v.color = some (.data x) ∧ (v.master = false → v.slot ≠ 0)
    | .bang => r.master = false ∧ r.slot = 0 ∧ q = beginPhase D r.copy true
    | .stop => (r.master = false ∧ q = some { r with color := some .stop, slot := 0 }) ∨
        (r.master = true ∧ q = afterMaster I r.copy) := by
  change (r.slot = 2 * I.p + 2 → r.master = false) at phase
  by_cases tail : r.slot = 2 * I.p + 2
  · rcases a with x | _ | _ <;> simp [tokenStep, tail] at h <;>
      subst_vars <;> simp_all [WellPhased, afterMaster]
  by_cases start : r.slot = 0
  · rcases a with (b | _ | d) | _ | _ <;>
      simp [tokenStep, start, afterMaster, beginPhase] at h ⊢ <;>
      grind [WellPhased, afterMaster, beginPhase]
  · by_cases bit : r.slot ≤ 2 * I.p
    · rcases a with (b | _ | d) | _ | _ <;> simp [tokenStep, tail, start, bit, readBit] at h ⊢
      split_ifs at h <;> simp_all [WellPhased] <;> grind [WellPhased]
    · rcases a with (b | _ | d) | _ | _ <;> simp [tokenStep, tail, start, bit, readTile] at h ⊢
      split_ifs at h <;> simp_all [WellPhased] <;> grind [WellPhased]

/-- A successful transition in a well-phased control updates the cut color on data and changes
or closes the appropriate field on a delimiter. -/
theorem step_shape {r : Registers D} {q : Control D} {a : Letter D}
    (phase : WellPhased I (some r)) (h : tokenStep I (some r) a = some q) :
    match a with
    | .data x => ∃ v, q = some v ∧ v.copy = r.copy ∧ v.master = r.master ∧
        v.color = some (.data x) ∧ (v.master = false → v.slot ≠ 0)
    | .bang => r.master = false ∧ r.slot = 0 ∧ q = beginPhase D r.copy true
    | .stop => (r.master = false ∧ q = some { r with color := some .stop, slot := 0 }) ∨
        (r.master = true ∧ q = afterMaster I r.copy) :=
  (step_spec I phase h).2

/-- A successful token transition preserves the restriction of payload slots to probes. -/
theorem phased_step {s q : Control D} {a : Letter D}
    (hs : WellPhased I s) (h : tokenStep I s a = some q) :
    WellPhased I q := by
  cases s with
  | none => cases h
  | some r => exact (step_spec I hs h).1

/-- Successful execution of a word preserves the restriction of payload slots to probes. -/
theorem phased_run {s q : Control D}
    (hs : WellPhased I s) {w} (h : run I s w = some q) : WellPhased I q := by
  induction w generalizing s with
  | nil => cases h; exact hs
  | cons a w ih =>
    obtain ⟨r, he, hr⟩ := Option.bind_eq_some_iff.mp h
    exact ih (phased_step I hs he) hr

/-- A cut's admission data consist of its copy number, traversal region and preceding token
color. -/
structure Paint (α : Type*) where
  /-- The index of the packet copy. -/
  copy : ℕ
  /-- Whether the cut belongs to the master. -/
  master : Bool
  /-- The preceding token in the field, with a sentinel at its start. -/
  color : Option (Token α)
  deriving DecidableEq

/-- Decide equality of the copy, field and color used at a cut. -/
add_decl_doc instDecidableEqPaint

/-- Extract the admission data from a live control, returning `none` at the final control. -/
def paint (s : Control D) : Option (Paint (CellLetter D)) :=
  s.map fun r => Paint.mk r.copy r.master r.color

/-- The initial cut of a field has the field-start sentinel as its color. -/
def fresh (j : ℕ) (b : Bool) : Paint (CellLetter D) := ⟨j, b, none⟩

/-- Update the copy, region and color visible to the admission test after reading a token. -/
def advancePaint (last : ℕ) :
    Option (Paint (CellLetter D)) → Letter D → Option (Paint (CellLetter D))
  | none, _ => none
  | some r, .data x => some { r with color := some (.data x) }
  | some r, .bang => some (fresh r.copy true)
  | some r, .stop =>
      if r.master then (if r.copy = last then none else some (fresh (r.copy + 1) false))
    else some { r with color := some .stop }

private theorem paint_step {s q : Control D} {a : Letter D} (hs : WellPhased I s)
    (h : tokenStep I s a = some q) : paint q = advancePaint (2 * I.p) (paint s) a := by
  cases s with
  | none => cases h
  | some r =>
    have syn := step_shape I hs h
    rcases a with x | _ | _
    · obtain ⟨v, rfl, hc, hm, hcol, _⟩ := syn; simp [paint, advancePaint, hc, hm, hcol]
    · rcases syn with ⟨hm, rfl⟩ | ⟨hm, rfl⟩ <;>
        simp [paint, advancePaint, hm, afterMaster, fresh, beginPhase]
      split <;> rfl
    · obtain ⟨_, _, rfl⟩ := syn; rfl

/-- Along a successful well-phased run, folding the color updates gives the admission data at
the endpoint. -/
theorem paint_run {s q : Control D} (hs : WellPhased I s) {w} (h : run I s w = some q) :
    paint q = w.foldl (advancePaint (2 * I.p)) (paint s) := by
  induction w generalizing s with
  | nil => cases h; rfl
  | cons a w ih =>
    obtain ⟨s', he, hr⟩ := Option.bind_eq_some_iff.mp h
    rw [List.foldl_cons, ← paint_step I hs he]; exact ih (phased_step I hs he) hr

private def staged (r : Registers D) (w : List (Letter D)) : Prop :=
  ∃ (past : List (Packet (CellLetter D))) (probes : List (List (CellLetter D)))
      (field : List (CellLetter D)), past.length = r.copy ∧
    w = past.flatMap Packet.render ++ probeText probes ++ (if r.master then [.bang] else []) ++
        field.map Token.data ∧
    (r.master = false → r.slot = 0 → field = [])

/-- The final control state can only be reached after precisely the prescribed
number of packets, each ending in its master delimiter. -/
theorem render_of_final {w} (h : run I (beginPhase D 0 false) w = some none) :
    ∃ ps : List (Packet (CellLetter D)),
      ps.length = 2 * I.p + 1 ∧ w = ps.flatMap Packet.render := by
  let Goal (q : Control D) (w : List (Letter D)) := match q with
    | none => ∃ ps : List (Packet (CellLetter D)),
        ps.length = 2 * I.p + 1 ∧ w = ps.flatMap Packet.render
    | some r => staged r w
  have go {q} (w) (hr : run I (beginPhase D 0 false) w = some q) : WellPhased I q ∧ Goal q w := by
    induction w using List.reverseRecOn generalizing q with
    | nil =>
      have eq : q = beginPhase D 0 false := Option.some.inj hr.symm
      subst q
      exact ⟨by simp [WellPhased, beginPhase], [], [], [], rfl, rfl, by simp⟩
    | append_singleton w a ih =>
      obtain ⟨s, hw, ha⟩ := (run_split I).mp hr
      have step : tokenStep I s a = some q := by simpa [run] using ha
      obtain ⟨phase, old⟩ := ih hw
      refine ⟨phased_step I phase step, ?_⟩
      cases s with
      | none => cases step
      | some r =>
        obtain ⟨done, ps, x, hj, text, empty⟩ := old
        have syn := step_shape I phase step
        rcases a with d | _ | _
        · obtain ⟨v, rfl, hc, hm, hcol, hn⟩ := syn
          refine ⟨done, ps, x ++ [d], hj.trans hc.symm, by simp [hm, text, List.append_assoc], ?_⟩
          exact fun he hs => (hn he hs).elim
        · rcases syn with ⟨hm, rfl⟩ | ⟨hm, rfl⟩
          · refine ⟨done, ps ++ [x], [], hj, ?_, by simp⟩
            simp [probeText, text, hm, List.append_assoc]
          · let P : Packet (CellLetter D) := ⟨ps, x⟩
            have he : w ++ [.stop] = (done ++ [P]).flatMap Packet.render := by
              simp [P, Packet.render, text, hm, List.append_assoc]
            by_cases last : r.copy = 2 * I.p
            · rw [show afterMaster I r.copy = none from ite_eq_left last]
              exact ⟨done ++ [P], by simp [hj, last], he⟩
            · rw [show afterMaster I r.copy = beginPhase D (r.copy + 1) false from ite_eq_right last]
              exact ⟨done ++ [P], [], [], by simp [hj], by simp [he, probeText], by simp⟩
        · obtain ⟨hm, hs, rfl⟩ := syn
          refine ⟨done, ps, [], hj, ?_, by simp⟩
          simp [text, hm, empty hm hs]
  exact (go w h).2

end Controller

open Controller

variable {α D : Type*}

/-- Select the master data or the complete probe text of a packet. -/
def Packet.field (P : Packet α) (master : Bool) : List (Token α) :=
  if master then P.master.map Token.data else probeText P.probes

/-- The probe field starts at the beginning of the packet; the master field starts after the
probe text and its field delimiter. -/
def Packet.lead (P : Packet α) (master : Bool) : List (Token α) :=
  if master then probeText P.probes ++ [.bang] else []

/-- A cut in a packet sequence is identified by a copy index, a field selector, and an offset up
to the end of that field. -/
structure FieldCut {α : Type*} (ps : List (Packet α)) where
  /-- The packet containing the cut. -/
  copy : Fin ps.length
  /-- Select the master field when true and the probe text otherwise. -/
  master : Bool
  /-- The number of tokens before the cut within its field. -/
  offset : ℕ
  /-- The offset is at most the field length, so the end cut is included. -/
  bound : offset ≤ (ps[copy].field master).length

namespace FieldCut

variable {ps : List (Packet α)}

/-- The absolute position of a field cut counts earlier packets, the lead into its field and the
offset within the field. -/
def pos (C : FieldCut ps) : ℕ :=
  ((ps.take C.copy.val).flatMap Packet.render).length + (ps[C.copy].lead C.master).length + C.offset

/-- The color at a field cut is its preceding token or the field-start sentinel. -/
def color (C : FieldCut ps) : Option (Token α) := cutColor (ps[C.copy].field C.master) C.offset

/-- Every nonterminal position of the rendered packets is the absolute position of a field cut. -/
theorem cover (ps : List (Packet α)) {i : ℕ} (hi : i < (ps.flatMap Packet.render).length) :
    ∃ C : FieldCut ps, C.pos = i := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    by_cases hp : i < p.render.length
    · by_cases h : i ≤ (probeText p.probes).length
      · exact ⟨⟨0, false, i, h⟩, by simp [pos, Packet.lead]⟩
      · let b := (probeText p.probes).length + 1
        have hb : i - b ≤ (p.master.map Token.data).length := by
          simp [Packet.render, b] at hp ⊢; omega
        exact ⟨⟨0, true, i - b, hb⟩, by simp [pos, Packet.lead, b]; omega⟩
    · obtain ⟨C, hC⟩ := ih (i := i - p.render.length)
        (by simp only [List.flatMap_cons, List.length_append] at hi; omega)
      let T : FieldCut (p :: ps) := ⟨C.copy.succ, C.master, C.offset, by simpa using C.bound⟩
      exact ⟨T, by simp [T, pos] at hC ⊢; omega⟩

/-- The word before a field cut consists of the earlier packets, the lead into its field and the
retained field prefix. -/
theorem prefix_at (C : FieldCut ps) :
    (ps.flatMap Packet.render).take C.pos = (ps.take C.copy.val).flatMap Packet.render ++
      ps[C.copy].lead C.master ++ (ps[C.copy].field C.master).take C.offset := by
  let Q := ps[C.copy]
  let pre := (ps.take C.copy.val).flatMap Packet.render
  have all : ps.flatMap Packet.render =
      pre ++ (Q.render ++ (ps.drop (C.copy.val + 1)).flatMap Packet.render) := by
    simpa only [pre, Q, List.append_assoc] using flatMap_at Packet.render ps C.copy
  rw [all]
  change (pre ++ _).take (pre.length + (Q.lead C.master).length + C.offset) = _
  rw [Nat.add_assoc, List.take_length_add_append]
  have hpre : ∃ t, Q.render = Q.lead C.master ++ (Q.field C.master ++ t) := by
    cases C.master <;> simp [Packet.lead, Packet.field, Packet.render, List.append_assoc]
  obtain ⟨t, ht⟩ := hpre
  rw [ht]; simp only [List.append_assoc, List.take_length_add_append]
  rw [List.take_append_of_le_length C.bound]

/-- Every field cut precedes the end of the complete packet sequence. -/
theorem pos_lt (C : FieldCut ps) : C.pos < (ps.flatMap Packet.render).length := by
  have len := congrArg List.length (flatMap_at Packet.render ps C.copy)
  have h := C.bound
  cases hm : C.master <;>
    simp only [hm, Packet.render, Packet.field, Packet.lead, pos,
      List.length_append, List.length_map,
      List.length_singleton, List.length_nil, Bool.false_eq_true,
      ite_false, ite_true] at h len ⊢ <;> omega

end FieldCut

namespace Controller

variable (last : ℕ)

/-- Reading a field without a phase change keeps its copy and field selector and records the
last token as its color. -/
theorem fold_field (j : ℕ) (mode : Bool) (xs : List (Letter D))
    (plain : ∀ x ∈ xs, x ≠ .bang ∧ (mode = true → x ≠ .stop)) :
    xs.foldl (advancePaint last) (some (fresh j mode)) = some ⟨j, mode, xs.getLast?⟩ := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih =>
    have h := plain a (by simp)
    rw [List.foldl_append, ih (fun x hx => plain x (List.mem_append_left _ hx))]
    cases a <;> cases mode <;> simp_all [advancePaint]

/-- Both fields exclude the phase delimiter, and the master also excludes the stop token. -/
theorem plain_field (p : Packet (CellLetter D)) (b : Bool) :
    ∀ a ∈ p.field b, a ≠ .bang ∧ (b = true → a ≠ .stop) := by
  cases b <;> simp [Packet.field, probeText]; grind

/-- Reading up to the selected field starts that field with its sentinel color. -/
theorem fold_lead (j : ℕ) (p : Packet (CellLetter D)) (b : Bool) :
    (p.lead b).foldl (advancePaint last) (some (fresh j false)) = some (fresh j b) := by
  cases b with
  | false => rfl
  | true =>
    change (p.field false ++ [Token.bang]).foldl _ _ = _
    rw [List.foldl_append, fold_field last j false _ (plain_field p false)]; rfl

/-- Reading a complete packet starts the next copy or finishes the input at the last copy. -/
theorem fold_packet (j : ℕ) (p : Packet (CellLetter D)) :
    p.render.foldl (advancePaint last) (some (fresh j false)) =
      if j = last then none else some (fresh (j + 1) false) := by
  change ((p.lead true ++ p.field true) ++ [Token.stop]).foldl _ _ = _
  rw [List.foldl_append, List.foldl_append, fold_lead,
    fold_field last j true _ (plain_field p true)]; rfl

/-- Reading an initial sequence of complete packets leaves the paint registers at the start of
the next copy. -/
theorem fold_before (ps : List (Packet (CellLetter D))) (hl : ps.length ≤ last) :
    (ps.flatMap Packet.render).foldl (advancePaint last) (
      some (fresh 0 false)) = some (fresh ps.length false) := by
  induction ps using List.reverseRecOn with
  | nil => rfl
  | append_singleton ps p ih =>
    simp only [List.length_append, List.length_singleton] at hl ⊢
    simp only [List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.foldl_append]
    rw [ih (by omega), fold_packet, ite_eq_right (by omega)]

/-- At a field cut, the paint registers recover its copy, field selector, and preceding token. -/
theorem paint_at {ps : List (Packet (CellLetter D))} (hlen : ps.length = last + 1) (C : FieldCut ps) :
    ((ps.flatMap Packet.render).take C.pos).foldl (advancePaint last) (some (fresh 0 false)) =
      some ⟨C.copy.val, C.master, C.color⟩ := by
  rw [C.prefix_at, List.foldl_append, List.foldl_append,
    fold_before last _ (by simp; have := C.copy.isLt; omega),
    List.length_take, Nat.min_eq_left C.copy.isLt.le, fold_lead,
    fold_field last C.copy C.master _ (fun x hx => plain_field _ _ x (List.mem_of_mem_take hx)),
    FieldCut.color, cutColor_eq_getLast?_take _ C.bound]

end Controller

namespace FieldCut

variable {t : ℕ} [DecidableEq D] (I : Square D) (e : D ≃ Fin t)
variable {ps : List (Packet (CellLetter D))}

private theorem registers_at (hl : ps.length = 2 * I.p + 1) (C : FieldCut ps)
    (final : run I (beginPhase D 0 false) (ps.flatMap Packet.render) = some none) :
    ∃ r, run I (beginPhase D 0 false) ((ps.flatMap Packet.render).take C.pos) = some (some r) ∧
      r.copy = C.copy.val ∧ r.master = C.master ∧ r.color = C.color := by
  let w := ps.flatMap Packet.render
  obtain ⟨q, hq, _⟩ := (run_split I (v := w.take C.pos) (w := w.drop C.pos)).mp
    (by rw [List.take_append_drop]; exact final)
  have h := (paint_run I (by simp [WellPhased, beginPhase]) hq).trans (paint_at _ hl C)
  cases q with
  | none => cases h
  | some r =>
    exact ⟨r, hq, congrArg Paint.copy (Option.some.inj h), congrArg Paint.master (Option.some.inj h),
      congrArg Paint.color (Option.some.inj h)⟩

/-- Test whether a cut's color comes from a data token. -/
def afterData (o : Option (Token α)) : Bool := match o with | some (.data _) => true | _ => false

/-- Two field cuts are related when their copies, fields, and distinct colors select a copy
test or a final probe-to-master test. -/
def related (last : ℕ) (A B : FieldCut ps) : Prop :=
  B.copy.val = last ∧ A.color ≠ B.color ∧
    ((A.copy.val < last ∧ A.master = B.master) ∨
     (A.copy.val = last ∧ A.master = false ∧ B.master = true ∧ afterData A.color = true))

/-- On a successful packet sequence, the reader admits two field cuts exactly when their copies,
fields, and colors satisfy `related`. -/
theorem pair_iff (hl : ps.length = 2 * I.p + 1) (A B : FieldCut ps)
    (final : run I (beginPhase D 0 false) (ps.flatMap Packet.render) = some none) :
    let w := ps.flatMap Packet.render
    ((tokenReader I e).dfa.eval (w.take A.pos), (tokenReader I e).dfa.eval (w.take B.pos)) ∈
      (tokenReader I e).pairs
      ↔ related (2 * I.p) A B := by
  obtain ⟨r, hr, rc, rm, ro⟩ := registers_at I hl A final
  obtain ⟨s, hs, sc, sm, so⟩ := registers_at I hl B final
  dsimp only
  rw [Controller.pair_iff]
  simp only [hr, hs, Option.some.injEq]
  simp_all [tokenAdmission, related, afterData, and_assoc]
  intro _ _
  rcases A.color with _ | (_ | _ | _) <;> rfl

end FieldCut

end DeciNSSE.LowerBound
