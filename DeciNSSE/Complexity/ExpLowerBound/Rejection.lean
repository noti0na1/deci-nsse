import DeciNSSE.Complexity.ExpLowerBound.BinNFA
import DeciNSSE.LowerBound.Emitter.Tracks
import DeciNSSE.Reader.Decision

/-! # The complement constraint system of a binary NFA

From a binary automaton `A` with states `Fin m`, `complementSystem n A` over a
covariant constructor of arity `n ≥ 2` has `m + 4` variables (`stateVar q` for each
state `q`, plus `xVar`, `yVar`, `gVar`, `bVar`) and at most `m + 2 * A.trans.length + 4`
literals.

Because upper-bounded variables (`{bVar, gVar, xVar}`) and lower-bounded variables
(`{yVar} ∪ {stateVar q}`) are completely disjoint, the system is both `Separated` and
`Polarized` (`LowerBound.Emitter.Tracks`). Hence:

- `Polarized.finite` gives a constructive finite solution (`satisfiableFin`).
- Syntactic trace analysis via `LabelReader.hole_iff_not_occurs` proves directly—with
  no semantic tree construction or classical choice—that the left side has no holes and
  the right holes are precisely the nonempty binary words on which `A` has no run
  (`sideHole_right_iff`).
- `LabelReader.hole_iff_unsafe` immediately transports this characterization to `Unsafe`
  and non-entailment across arbitrary, regular, and finite trees.

## Main declarations

- `complementSystem`, `complementSystem_length_le`
- `satisfiableFin`
- `not_sideHole_left`, `sideHole_right_iff`, `sideHole_iff`, `unsafe_iff`
- `not_entailsFin`, `not_entailsReg`, `not_entails`
-/

namespace DeciNSSE.Complexity.ExpLowerBound.Rejection

open LowerBound LabelReader Spine SignDuality

variable {n m : ℕ}

/-- The child vector sending `0 ↦ a₀`, `1 ↦ a₁`, and every direction `i ≥ 2` to `d`. -/
def binaryChildren {α : Type*} (a₀ a₁ d : α) (i : Fin n) : α :=
  if i.val = 0 then a₀ else if i.val = 1 then a₁ else d

/-- The child vector placing `v` in direction `a : Fin 2` and `d` elsewhere. -/
def letterChildren {α : Type*} (a : Fin 2) (v d : α) (i : Fin n) : α :=
  if i.val = a.val then v else d

/-- The variable `Y_q` of a state. -/
def stateVar (q : Fin m) : Var (m + 4) := Fin.castAdd 4 q

/-- The auxiliary variable with the given index. -/
def auxVar (i : Fin 4) : Var (m + 4) := Fin.natAdd m i

/-- The left side `x` of the query. -/
def xVar : Var (m + 4) := auxVar 0
/-- The right side `y` of the query. -/
def yVar : Var (m + 4) := auxVar 1
/-- The variable `g`, which confines `x` to the binary directions. -/
def gVar : Var (m + 4) := auxVar 2
/-- The variable `b`, equal to bottom. -/
def bVar : Var (m + 4) := auxVar 3

@[simp] private theorem stateVar_inj {p q : Fin m} : stateVar p = stateVar q ↔ p = q := by
  simp [stateVar, Fin.ext_iff]

@[simp] private theorem stateVar_ne_aux (q : Fin m) (i : Fin 4) : stateVar q ≠ auxVar i := by
  simp [stateVar, auxVar, Fin.ext_iff]; omega

@[simp] private theorem auxVar_inj {i j : Fin 4} : auxVar (m := m) i = auxVar j ↔ i = j := by
  simp [auxVar, Fin.ext_iff]

/-- The complement constraint system of a binary NFA `A`, with query `xVar ≤ yVar`. -/
def complementSystem (n : ℕ) {m : ℕ} (A : BinNFA m) : ConstraintSystem n (m + 4) :=
  [.eqBot bVar, .leF gVar (binaryChildren gVar gVar bVar),
    .leF xVar (binaryChildren gVar gVar bVar), .fLe (binaryChildren bVar bVar bVar) yVar] ++
  (List.finRange m).map (fun q => .fLe (binaryChildren bVar bVar bVar) (stateVar q)) ++
  A.trans.map (fun t => .fLe (letterChildren t.2.1 (stateVar t.2.2) bVar) (stateVar t.1)) ++
  (A.trans.filter fun t => A.init t.1).map
    (fun t => .fLe (letterChildren t.2.1 (stateVar t.2.2) bVar) yVar)

/-- The literal count: four, one per state, one per transition, and one per transition from
an initial state. -/
theorem complementSystem_length (n : ℕ) {m : ℕ} (A : BinNFA m) :
    (complementSystem n A).length =
      m + A.trans.length + (A.trans.filter fun t => A.init t.1).length + 4 := by
  simp only [complementSystem, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_finRange]
  omega

/-- The system has at most `m + 2 * A.trans.length + 4` literals. -/
theorem complementSystem_length_le (n : ℕ) {m : ℕ} (A : BinNFA m) :
    (complementSystem n A).length ≤ m + 2 * A.trans.length + 4 := by
  have := List.length_filter_le (fun t => A.init t.1) A.trans
  rw [complementSystem_length]
  omega

/-! ### Syntactic membership, separation, and polarization -/

private theorem mem_leF_iff (A : BinNFA m) (v : Var (m + 4)) (a : Fin n → Var (m + 4)) :
    Lit.leF v a ∈ complementSystem n A ↔
      (v = gVar ∨ v = xVar) ∧ a = binaryChildren gVar gVar bVar := by
  simp [complementSystem]; grind

private theorem mem_fLe_iff (A : BinNFA m) (v : Var (m + 4)) (a : Fin n → Var (m + 4)) :
    Lit.fLe a v ∈ complementSystem n A ↔
      (v = yVar ∧ (a = binaryChildren bVar bVar bVar ∨
        ∃ q b r, (q, b, r) ∈ A.trans ∧ A.init q = true ∧
          a = letterChildren b (stateVar r) bVar)) ∨
      ∃ q : Fin m, v = stateVar q ∧ (a = binaryChildren bVar bVar bVar ∨
        ∃ b r, (q, b, r) ∈ A.trans ∧ a = letterChildren b (stateVar r) bVar) := by
  simp only [complementSystem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_finRange, true_and, List.mem_filter, Prod.exists, Lit.fLe.injEq,
    reduceCtorEq, false_or]
  constructor
  · rintro (((⟨rfl, rfl⟩ | ⟨q, rfl, rfl⟩) | ⟨q, b, r, ht, rfl, rfl⟩) | ⟨q, b, r, ⟨ht, hi⟩, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inr ⟨q, rfl, Or.inl rfl⟩
    · exact Or.inr ⟨q, rfl, Or.inr ⟨b, r, ht, rfl⟩⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨q, b, r, ht, hi, rfl⟩⟩
  · rintro (⟨rfl, rfl | ⟨q, b, r, ht, hi, rfl⟩⟩ | ⟨q, rfl, rfl | ⟨b, r, ht, rfl⟩⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr ⟨q, b, r, ⟨ht, hi⟩, rfl, rfl⟩
    · exact Or.inl (Or.inl (Or.inr ⟨q, rfl, rfl⟩))
    · exact Or.inl (Or.inr ⟨q, b, r, ht, rfl, rfl⟩)

private theorem leafLit_iff (A : BinNFA m) (b : Bool) (v : Var (m + 4)) :
    leafLit b v ∈ complementSystem n A ↔ b = false ∧ v = bVar := by
  cases b <;> simp [leafLit, complementSystem]

/-- Upper and lower constructor roots are disjoint in `complementSystem n A`. -/
theorem separated (A : BinNFA m) : Separated (complementSystem n A) := by
  intro v a b hl hu
  obtain ⟨hv, _⟩ := (mem_leF_iff A v b).mp hu
  rcases (mem_fLe_iff A v a).mp hl with ⟨rfl, _⟩ | ⟨q, rfl, _⟩
  · rcases hv with h | h <;> simp [yVar, gVar, xVar] at h
  · rcases hv with h | h <;> exact stateVar_ne_aux q _ h

/-- Upper-bounded and lower-bounded variables are disjoint in `complementSystem n A`. -/
theorem polarized (A : BinNFA m) : Polarized (complementSystem n A) := by
  intro v hb ht
  have hL : v = yVar ∨ ∃ q, v = stateVar q := by
    rcases ht with ⟨a, ha⟩ | ht
    · rcases (mem_fLe_iff A v a).mp ha with ⟨rfl, _⟩ | ⟨q, rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨q, rfl⟩
    · exact Bool.noConfusion ((leafLit_iff A true v).mp ht).1
  have hU : v = gVar ∨ v = xVar ∨ v = bVar := by
    rcases hb with ⟨a, ha⟩ | hb
    · rcases ((mem_leF_iff A v a).mp ha).1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((leafLit_iff A false v).mp hb).2)
  rcases hL with rfl | ⟨q, rfl⟩ <;>
    rcases hU with h | h | h
  · simp [yVar, gVar] at h
  · simp [yVar, xVar] at h
  · simp [yVar, bVar] at h
  · exact stateVar_ne_aux q _ h
  · exact stateVar_ne_aux q _ h
  · exact stateVar_ne_aux q _ h

/-- `complementSystem n A` has a finite solution under the covariant variance. -/
theorem satisfiableFin (A : BinNFA m) :
    SatisfiableFin (fun _ => false) (complementSystem n A) :=
  (polarized A).finite (fun _ => false)

/-! ### Exact trace analysis -/

private def IsBinWord (w : List (Fin n)) : Prop := ∀ i ∈ w, i.val < 2

private instance instDecidableIsBinWord (w : List (Fin n)) : Decidable (IsBinWord w) :=
  inferInstanceAs (Decidable (∀ i ∈ w, i.val < 2))

private theorem isBinWord_iff (hn : 2 ≤ n) (w : List (Fin n)) :
    IsBinWord w ↔ ∃ u : List (Fin 2), w = u.map (Fin.castLE hn) := by
  induction w with
  | nil => exact ⟨fun _ => ⟨[], rfl⟩, fun _ => by simp [IsBinWord]⟩
  | cons a w ih =>
    simp only [IsBinWord, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨ha, hw⟩
      obtain ⟨u, rfl⟩ := ih.mp hw
      exact ⟨⟨a.val, ha⟩ :: u, by simp⟩
    · rintro ⟨u, hu⟩
      cases u with
      | nil => cases hu
      | cons b u =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hu
        exact ⟨b.isLt, ih.mpr ⟨u, rfl⟩⟩

private theorem trace_false_step (A : BinNFA m) (i : Fin n) (v z : Var (m + 4)) :
    Trace (complementSystem n A) false [i] v z ↔
      (v = gVar ∨ v = xVar) ∧ z = (if i.val < 2 then gVar else bVar) := by
  simp only [Trace, nodeLit, Bool.false_eq_true, ite_false, mem_leF_iff, and_assoc,
    exists_and_left, exists_eq_left]
  refine and_congr_right fun _ => ?_
  unfold binaryChildren
  split_ifs <;> simp_all [eq_comm]
  omega

private theorem trace_false_xVar_of_bin (A : BinNFA m) {w : List (Fin n)} (hw : IsBinWord w)
    (z : Var (m + 4)) :
    Trace (complementSystem n A) false w xVar z ↔ z = (if w = [] then xVar else gVar) := by
  induction w using List.reverseRecOn generalizing z with
  | nil => simp [Trace, eq_comm]
  | append_singleton w i ih =>
    have hi : i.val < 2 := hw i (by simp)
    have hw' : IsBinWord w := fun j hj => hw j (List.mem_append_left _ hj)
    rw [trace_append]
    simp only [ih hw', trace_false_step, hi, ite_true, exists_eq_left,
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil i []), ite_false]
    split_ifs <;> simp

private theorem exists_trace_false_bVar_of_not_bin (A : BinNFA m) {w : List (Fin n)}
    (hw : ¬ IsBinWord w) :
    ∃ p, p <+: w ∧ Trace (complementSystem n A) false p xVar bVar := by
  have hex : ∃ j, ∃ h : j < w.length, ¬ (w[j]'h).val < 2 := by
    simp only [IsBinWord, not_forall] at hw
    obtain ⟨a, ha, hge⟩ := hw
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨j, hj, hge⟩
  let j := Nat.find hex
  obtain ⟨hj, hge⟩ := Nat.find_spec hex
  have hbin : IsBinWord (w.take j) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [List.length_take] at hi
    have hij : i < j := by omega
    have hiw : i < w.length := by omega
    have hmin := Nat.find_min hex hij
    push Not at hmin
    rw [List.getElem_take]
    exact hmin hiw
  refine ⟨w.take (j + 1), List.take_prefix .., ?_⟩
  rw [List.take_succ_eq_append_getElem hj, trace_append]
  refine ⟨if w.take j = [] then xVar else gVar, (trace_false_xVar_of_bin A hbin _).mpr rfl, ?_⟩
  rw [trace_false_step, ite_eq_right hge]
  split_ifs <;> simp

private theorem trace_true_yVar_targets (A : BinNFA m) {w : List (Fin n)} {z : Var (m + 4)}
    (h : Trace (complementSystem n A) true w yVar z) :
    (w = [] ∧ z = yVar) ∨ z = bVar ∨ ∃ q, z = stateVar q := by
  induction w using List.reverseRecOn generalizing z with
  | nil => exact Or.inl ⟨rfl, h.symm⟩
  | append_singleton w i _ =>
    obtain ⟨v, _, hstep⟩ := (trace_append ..).mp h
    obtain ⟨a, ha, rfl⟩ : ∃ a, Lit.fLe a v ∈ complementSystem n A ∧ a i = z := hstep
    rcases (mem_fLe_iff A v a).mp ha with ⟨_, rfl | ⟨_, _, r, _, _, rfl⟩⟩ | ⟨_, _, rfl | ⟨_, r, _, rfl⟩⟩
    · right; left; unfold binaryChildren; split_ifs <;> rfl
    · right; unfold letterChildren; split_ifs <;> [exact Or.inr ⟨r, rfl⟩; exact Or.inl rfl]
    · right; left; unfold binaryChildren; split_ifs <;> rfl
    · right; unfold letterChildren; split_ifs <;> [exact Or.inr ⟨r, rfl⟩; exact Or.inl rfl]

private theorem trace_true_step_stateVar (hn : 2 ≤ n) (A : BinNFA m) (a : Fin 2)
    (v : Var (m + 4)) (r : Fin m) :
    Trace (complementSystem n A) true [Fin.castLE hn a] v (stateVar r) ↔
      (v = yVar ∧ ∃ q, A.init q = true ∧ (q, a, r) ∈ A.trans) ∨
      ∃ p, v = stateVar p ∧ (p, a, r) ∈ A.trans := by
  change (∃ t, Lit.fLe t v ∈ complementSystem n A ∧ t (Fin.castLE hn a) = stateVar r) ↔ _
  simp only [mem_fLe_iff]
  have hbc : binaryChildren (n := n) (bVar (m := m)) bVar bVar (Fin.castLE hn a) ≠ stateVar r := by
    unfold binaryChildren; split_ifs <;> exact (stateVar_ne_aux r _).symm
  have hlc (b : Fin 2) (r' : Fin m) :
      letterChildren (n := n) b (stateVar r') bVar (Fin.castLE hn a) = stateVar r ↔
        b = a ∧ r' = r := by
    unfold letterChildren
    by_cases h : a.val = b.val
    · have hab : b = a := Fin.ext h.symm
      subst hab; simp
    · simp only [Fin.val_castLE, h, ite_false]
      exact ⟨fun he => ((stateVar_ne_aux r _).symm he).elim, fun ⟨hab, _⟩ => (h (hab ▸ rfl)).elim⟩
  constructor
  · rintro ⟨t, ⟨rfl, rfl | ⟨q, b, r', ht, hi, rfl⟩⟩ | ⟨p, rfl, rfl | ⟨b, r', ht, rfl⟩⟩, he⟩
    · exact (hbc he).elim
    · obtain ⟨rfl, rfl⟩ := (hlc b r').mp he
      exact Or.inl ⟨rfl, q, hi, ht⟩
    · exact (hbc he).elim
    · obtain ⟨rfl, rfl⟩ := (hlc b r').mp he
      exact Or.inr ⟨p, rfl, ht⟩
  · rintro (⟨rfl, q, hi, ht⟩ | ⟨p, rfl, ht⟩)
    · exact ⟨letterChildren a (stateVar r) bVar, Or.inl ⟨rfl, Or.inr ⟨q, a, r, ht, hi, rfl⟩⟩,
        (hlc a r).mpr ⟨rfl, rfl⟩⟩
    · exact ⟨letterChildren a (stateVar r) bVar, Or.inr ⟨p, rfl, Or.inr ⟨a, r, ht, rfl⟩⟩,
        (hlc a r).mpr ⟨rfl, rfl⟩⟩

private theorem trace_true_yVar_stateVar_iff (hn : 2 ≤ n) (A : BinNFA m)
    {u : List (Fin 2)} (hu : u ≠ []) (r : Fin m) :
    Trace (complementSystem n A) true (u.map (Fin.castLE hn)) yVar (stateVar r) ↔
      ∃ q, A.init q = true ∧ r ∈ A.toNFA.evalFrom {q} u := by
  induction u using List.reverseRecOn generalizing r with
  | nil => exact (hu rfl).elim
  | append_singleton u a ih =>
    cases u with
    | nil =>
      simp only [List.nil_append, List.map_singleton, trace_true_step_stateVar hn, true_and,
        NFA.evalFrom_singleton, NFA.stepSet_singleton, BinNFA.mem_toNFA_step]
      exact ⟨fun h => h.elim id fun ⟨p, hp, _⟩ => ((stateVar_ne_aux p _).symm hp).elim, Or.inl⟩
    | cons b u =>
      have hne : b :: u ≠ [] := List.cons_ne_nil _ _
      rw [List.map_append, List.map_singleton, trace_append]
      constructor
      · rintro ⟨v, hv, hstep⟩
        rcases (trace_true_step_stateVar hn A a v r).mp hstep with ⟨rfl, _⟩ | ⟨p, rfl, ht⟩
        · rcases trace_true_yVar_targets A hv with ⟨he, _⟩ | h | ⟨p, hp⟩
          · simp at he
          · simp [yVar, bVar] at h
          · exact ((stateVar_ne_aux p _).symm hp).elim
        · obtain ⟨q, hi, hev⟩ := (ih hne p).mp hv
          refine ⟨q, hi, ?_⟩
          rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
          exact ⟨p, hev, ht⟩
      · rintro ⟨q, hi, hev⟩
        rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet] at hev
        obtain ⟨p, hp, ht⟩ := hev
        exact ⟨stateVar p, (ih hne p).mpr ⟨q, hi, hp⟩,
          (trace_true_step_stateVar hn A a _ r).mpr (Or.inr ⟨p, rfl, ht⟩)⟩

/-! ### Holes, unsafety, and non-entailment -/

/-- The left side of `complementSystem n A` never has a hole. -/
theorem not_sideHole_left (A : BinNFA m) (w : List (Fin n)) :
    ¬ SideHole (fun _ => false) (complementSystem n A) xVar yVar .left w := by
  let c : Fin n → Bool := fun _ => false
  let Z := complementSystem n A
  let ψ := signed c Z
  let F := singleTrack Z false
  have sep : Separated ψ := (separated A).signed c
  rw [SideHole, side, LabelReader.hole_iff_not_occurs]
  change ¬ ¬ Occurs ψ (F.var false xVar) (F.var false yVar) w
  apply not_not_intro
  by_cases hbin : IsBinWord w
  · apply Or.inr (Or.inl _)
    refine ⟨F.var false (if w = [] then xVar else gVar), ?_, ?_⟩
    · rw [upper_trace sep, F.path_iff]
      exact ⟨_, (trace_false_xVar_of_bin A hbin _).mpr rfl, rfl⟩
    · exact (F.has_node false false _).mpr
        ⟨binaryChildren gVar gVar bVar, (mem_leF_iff A _ _).mpr ⟨by split_ifs <;> simp, rfl⟩⟩
  · obtain ⟨p, hp, htr⟩ := exists_trace_false_bVar_of_not_bin A hbin
    refine Or.inl ⟨p.length, hp.length_le, ?_⟩
    rw [← List.prefix_iff_eq_take.mp hp]
    refine Or.inl ⟨F.var false bVar, ?_, ?_⟩
    · rw [upper_trace sep, F.path_iff]
      exact ⟨bVar, htr, rfl⟩
    · exact (F.leaf false false bVar).mpr ((leafLit_iff A false bVar).mpr ⟨rfl, rfl⟩)

/-- The right holes of `complementSystem n A` are precisely the nonempty binary words on
which `A` has no run from any initial state. -/
theorem sideHole_right_iff (hn : 2 ≤ n) (A : BinNFA m) (w : List (Fin n)) :
    SideHole (fun _ => false) (complementSystem n A) xVar yVar .right w ↔
      ∃ u : List (Fin 2), u ≠ [] ∧ w = u.map (Fin.castLE hn) ∧
        ¬ ∃ q r, A.init q = true ∧ r ∈ A.toNFA.evalFrom {q} u := by
  let c : Fin n → Bool := fun _ => false
  let Z := complementSystem n A
  let ψ := signed c Z
  let F := singleTrack Z true
  have sep : Separated ψ := (separated A).signed c
  have hU (z : Var (2 * (m + 4))) (t : List (Fin n)) (x : Var (m + 4)) :
      UpperAt ψ t (F.var false x) z ↔ ∃ y, Trace Z true t x y ∧ z = F.var false y := by
    rw [upper_trace sep, F.path_iff]; simp [F, singleTrack]
  have hL (z : Var (2 * (m + 4))) (t : List (Fin n)) (x : Var (m + 4)) :
      LowerAt ψ t z (F.var false x) ↔ ∃ y, Trace Z false t x y ∧ z = F.var false y := by
    rw [lower_trace sep, F.path_iff]; simp [F, singleTrack]
  have hdisj {a b : Var (m + 4)} (ha : a = yVar ∨ a = bVar ∨ ∃ q, a = stateVar q)
      (hb : b = xVar ∨ b = gVar) : a ≠ b := by
    rcases ha with rfl | rfl | ⟨q, rfl⟩ <;> rcases hb with rfl | rfl
    · simp [yVar, xVar]
    · simp [yVar, gVar]
    · simp [bVar, xVar]
    · simp [bVar, gVar]
    · exact stateVar_ne_aux q _
    · exact stateVar_ne_aux q _
  rw [SideHole, side, LabelReader.hole_iff_not_occurs]
  change ¬ Occurs ψ (F.var false yVar) (F.var false xVar) w ↔ _
  by_cases hbin : IsBinWord w
  · obtain ⟨u, rfl⟩ := (isBinWord_iff hn w).mp hbin
    have hbinTake (i : ℕ) : IsBinWord ((u.map (Fin.castLE hn)).take i) :=
      fun a ha => hbin a (List.mem_of_mem_take ha)
    have noReady (i : ℕ) :
        ¬ ReadyAt ψ (F.var false yVar) (F.var false xVar) ((u.map (Fin.castLE hn)).take i) := by
      rintro (⟨z, hz, hb⟩ | ⟨z, hz, ht⟩ | ⟨z, hu, hl⟩)
      · obtain ⟨y, -, rfl⟩ := (hU _ _ _).mp hz
        exact Bool.noConfusion ((leafLit_iff A true y).mp ((F.leaf false false y).mp hb)).1
      · obtain ⟨y, hy, rfl⟩ := (hL _ _ _).mp hz
        obtain ⟨-, rfl⟩ := (leafLit_iff A false y).mp ((F.leaf true false y).mp ht)
        have h' := (trace_false_xVar_of_bin A (hbinTake i) bVar).mp hy
        split_ifs at h' <;> simp [bVar, xVar, gVar] at h'
      · obtain ⟨a, ha, rfl⟩ := (hU _ _ _).mp hu
        obtain ⟨b, hb, he⟩ := (hL _ _ _).mp hl
        obtain ⟨-, rfl⟩ := (F.eq ..).mp he
        have hb' := (trace_false_xVar_of_bin A (hbinTake i) a).mp hb
        have ha' := trace_true_yVar_targets A ha
        exact hdisj (ha'.imp And.right id) (by split_ifs at hb' <;> [exact Or.inl hb'; exact Or.inr hb']) rfl
    have noAdmit (s e : ℕ) :
        ¬ ((∃ z, LowerAt ψ ((u.map (Fin.castLE hn)).take s) z (F.var false xVar) ∧
            UpperAt ψ ((u.map (Fin.castLE hn)).take e) (F.var false yVar) z) ∨
          ∃ z, UpperAt ψ ((u.map (Fin.castLE hn)).take s) (F.var false yVar) z ∧
            UpperAt ψ ((u.map (Fin.castLE hn)).take e) (F.var false yVar) (flipV z)) := by
      rintro (⟨z, hl, hu⟩ | ⟨z, h₁, h₂⟩)
      · obtain ⟨b, hb, rfl⟩ := (hL _ _ _).mp hl
        obtain ⟨a, ha, he⟩ := (hU _ _ _).mp hu
        obtain ⟨-, rfl⟩ := (F.eq ..).mp he
        have hb' := (trace_false_xVar_of_bin A (hbinTake s) b).mp hb
        have ha' := trace_true_yVar_targets A ha
        exact hdisj (ha'.imp And.right id) (by split_ifs at hb' <;> [exact Or.inl hb'; exact Or.inr hb']) rfl
      · obtain ⟨a, -, rfl⟩ := (hU _ _ _).mp h₁
        obtain ⟨b, -, he⟩ := (hU _ _ _).mp h₂
        exact F.noFlip _ _ _ _ he
    have hChild : ChildAt ψ (F.var false yVar) (u.map (Fin.castLE hn)) ↔
        u = [] ∨ ∃ q r, A.init q = true ∧ r ∈ A.toNFA.evalFrom {q} u := by
      simp only [ChildAt, hU]
      constructor
      · rintro ⟨z, ⟨v, hv, rfl⟩, hnode⟩
        obtain ⟨t, ht⟩ := (F.has_node false false v).mp hnode
        rcases (mem_fLe_iff A v t).mp ht with ⟨rfl, _⟩ | ⟨r, rfl, _⟩
        · rcases trace_true_yVar_targets A hv with ⟨he, _⟩ | h | ⟨q, hq⟩
          · exact Or.inl (List.map_eq_nil_iff.mp he)
          · simp [yVar, bVar] at h
          · exact ((stateVar_ne_aux q _).symm hq).elim
        · by_cases hu : u = []
          · exact Or.inl hu
          · obtain ⟨q, hi, hev⟩ := (trace_true_yVar_stateVar_iff hn A hu r).mp hv
            exact Or.inr ⟨q, r, hi, hev⟩
      · rintro (rfl | ⟨q, r, hi, hev⟩)
        · refine ⟨F.var false yVar, ⟨yVar, rfl, rfl⟩, (F.has_node false false yVar).mpr ?_⟩
          exact ⟨binaryChildren bVar bVar bVar, (mem_fLe_iff A yVar _).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
        · by_cases hu : u = []
          · subst hu
            refine ⟨F.var false yVar, ⟨yVar, rfl, rfl⟩, (F.has_node false false yVar).mpr ?_⟩
            exact ⟨binaryChildren bVar bVar bVar, (mem_fLe_iff A yVar _).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
          · refine ⟨F.var false (stateVar r),
              ⟨stateVar r, (trace_true_yVar_stateVar_iff hn A hu r).mpr ⟨q, hi, hev⟩, rfl⟩,
              (F.has_node false false (stateVar r)).mpr ?_⟩
            exact ⟨binaryChildren bVar bVar bVar,
              (mem_fLe_iff A (stateVar r) _).mpr (Or.inr ⟨r, rfl, Or.inl rfl⟩)⟩
    have hOcc : Occurs ψ (F.var false yVar) (F.var false xVar) (u.map (Fin.castLE hn)) ↔
        u = [] ∨ ∃ q r, A.init q = true ∧ r ∈ A.toNFA.evalFrom {q} u := by
      unfold Occurs
      constructor
      · rintro (⟨i, _, hr⟩ | hc | ⟨s, e, _, _, _, ha⟩)
        · exact (noReady i hr).elim
        · exact hChild.mp hc
        · exact (noAdmit s e ha).elim
      · exact fun h => Or.inr (Or.inl (hChild.mpr h))
    rw [hOcc, not_or]
    constructor
    · rintro ⟨hne, hno⟩
      exact ⟨u, hne, rfl, hno⟩
    · rintro ⟨u', hne, heq, hno⟩
      obtain rfl := List.map_injective_iff.mpr (Fin.castLE_injective hn) heq
      exact ⟨hne, hno⟩
  · have hOcc : Occurs ψ (F.var false yVar) (F.var false xVar) w := by
      obtain ⟨p, hp, htr⟩ := exists_trace_false_bVar_of_not_bin A hbin
      refine Or.inl ⟨p.length, hp.length_le, ?_⟩
      rw [← List.prefix_iff_eq_take.mp hp]
      refine Or.inr (Or.inl ⟨F.var false bVar, (hL _ _ _).mpr ⟨bVar, htr, rfl⟩, ?_⟩)
      exact (F.leaf true false bVar).mpr ((leafLit_iff A false bVar).mpr ⟨rfl, rfl⟩)
    exact ⟨fun h => (h hOcc).elim, fun ⟨u, _, heq, _⟩ => (hbin ((isBinWord_iff hn w).mpr ⟨u, heq⟩)).elim⟩

/-- For an all-final `BinNFA` accepting exactly the words without nonempty prefix `W`, the
holes of `complementSystem n A` are precisely the binary extensions of `W` on the right side. -/
theorem sideHole_iff (hn : 2 ≤ n) {A : BinNFA m} {W : List (Fin 2)}
    (hfin : ∀ q, A.final q = true) (hW : W ≠ [])
    (hA : ∀ u, u ∈ A.toNFA.accepts ↔ ¬ W <+: u) (θ : Side) (w : List (Fin n)) :
    SideHole (fun _ => false) (complementSystem n A) xVar yVar θ w ↔
      θ = .right ∧ ∃ v, w = (W ++ v).map (Fin.castLE hn) := by
  cases θ with
  | left =>
    simp [not_sideHole_left A w]
  | right =>
    rw [sideHole_right_iff hn A w]
    simp only [true_and]
    have hrun (u : List (Fin 2)) :
        (∃ q r, A.init q = true ∧ r ∈ A.toNFA.evalFrom {q} u) ↔ ¬ W <+: u := by
      rw [← hA u, BinNFA.mem_toNFA_accepts]
      simp [hfin]
    constructor
    · rintro ⟨u, -, rfl, hno⟩
      have hpre : W <+: u := Decidable.by_contra fun hnp => hno ((hrun u).mpr hnp)
      obtain ⟨v, rfl⟩ := hpre
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      refine ⟨W ++ v, List.append_ne_nil_of_left_ne_nil hW v, rfl, ?_⟩
      rw [hrun]; exact not_not_intro (List.prefix_append W v)

/-- The unsafe words of `complementSystem n A` agree with its side-reader holes. -/
theorem unsafe_iff (hn : 2 ≤ n) {A : BinNFA m} {W : List (Fin 2)}
    (hfin : ∀ q, A.final q = true) (hW : W ≠ [])
    (hA : ∀ u, u ∈ A.toNFA.accepts ↔ ¬ W <+: u) (θ : Side) (w : List (Fin n)) :
    Unsafe (fun _ => false) (complementSystem n A) xVar yVar θ w ↔
      θ = .right ∧ ∃ v, w = (W ++ v).map (Fin.castLE hn) := by
  have hsat : Satisfiable (fun _ => false) (complementSystem n A) :=
    let ⟨σ, hσ⟩ := satisfiableFin A; ⟨FiniteTree.toTree ∘ σ, hσ⟩
  exact (LabelReader.hole_iff_unsafe hsat θ w).symm.trans (sideHole_iff hn hfin hW hA θ w)

/-- Entailment fails over arbitrary trees. -/
theorem not_entails (hn : 2 ≤ n) {A : BinNFA m} {W : List (Fin 2)}
    (hfin : ∀ q, A.final q = true) (hW : W ≠ [])
    (hA : ∀ u, u ∈ A.toNFA.accepts ↔ ¬ W <+: u) :
    ¬ Entails (fun _ => false) (complementSystem n A) xVar yVar := by
  have hsat : Satisfiable (fun _ => false) (complementSystem n A) :=
    let ⟨σ, hσ⟩ := satisfiableFin A; ⟨FiniteTree.toTree ∘ σ, hσ⟩
  rw [LabelReader.entails_iff_no_holes ((satB_iff _ _).mpr hsat)]
  rintro ⟨-, hr⟩
  exact hr ⟨W.map (Fin.castLE hn), (sideHole_iff hn hfin hW hA .right _).mpr ⟨rfl, [], by simp⟩⟩

/-- Entailment fails over regular trees. -/
theorem not_entailsReg (hn : 2 ≤ n) {A : BinNFA m} {W : List (Fin 2)}
    (hfin : ∀ q, A.final q = true) (hW : W ≠ [])
    (hA : ∀ u, u ∈ A.toNFA.accepts ↔ ¬ W <+: u) :
    ¬ EntailsReg (fun _ => false) (complementSystem n A) xVar yVar := by
  rw [entailsReg_iff_entails]
  exact not_entails hn hfin hW hA

/-- Entailment fails over finite trees. -/
theorem not_entailsFin (hn : 2 ≤ n) {A : BinNFA m} {W : List (Fin 2)}
    (hfin : ∀ q, A.final q = true) (hW : W ≠ [])
    (hA : ∀ u, u ∈ A.toNFA.accepts ↔ ¬ W <+: u) :
    ¬ EntailsFin (fun _ => false) (complementSystem n A) xVar yVar := by
  rw [entailsFin_iff]
  rintro (hns | he)
  · exact hns (satisfiableFin A)
  · exact not_entails hn hfin hW hA he

end DeciNSSE.Complexity.ExpLowerBound.Rejection
