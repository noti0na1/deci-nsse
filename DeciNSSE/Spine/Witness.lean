import DeciNSSE.Spine.Syntax

/-! # Solutions and top-prefix witnesses of the spine extension

A solution of `twoSpineExtension` restricts to a top-prefix witness along `w` for the
signed roots `X` and `Y`. Conversely, a top-prefix witness extends along the traces of its
roots to a solution of `twoSpineExtension`. Hence a witness exists exactly when the
four-spine extension has no label clash.

## Main declarations

- `Spine.witness_of_sat`, `Spine.extend`, `Spine.extend_sat`: restriction and canonical
  extension between solutions and top-prefix witnesses.
- `Spine.witness_iff_not_labelClash`: top-prefix witnesses exist iff the four-spine
  extension has no label clash.
-/

namespace DeciNSSE.Spine

open SignDuality Safety

variable {n k : ℕ} {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {X Y : Var (2 * k)}
  {w : List (Fin n)}

/-- Along a lower spine, a solution stays below the trace of the spine root. -/
private theorem lowerVar_le_trace {M : Var (2 * (k + (2 * w.length + 2))) → Tree n}
    (hM : Covariant.Sat M (fourSpineExtension c ϕ X Y w)) (s : Bool) :
    ∀ j ≤ w.length, M (lowerVar c X Y w s j) ≤ trace (M (lowerVar c X Y w s 0)) (w.take j)
  | 0, _ => by simp
  | j + 1, hj => by
    have hd := descend_mono (hM _ (link_mem (ϕ := ϕ) s (by omega : j < w.length))) w[j]
    simp only [descend_node, Function.comp_apply, linkChildren_self] at hd
    rw [List.take_succ_eq_append_getElem (by omega), trace_snoc]
    exact le_trans hd (descend_mono (lowerVar_le_trace hM s j (by omega)) _)

/-- Restriction to the old variables commutes with normalization. -/
theorem normalized_comp_castAdd (c : Fin n → Bool) {M : ℕ} (ρ : Var (k + M) → Tree n) :
    normalized c (ρ ∘ Fin.castAdd M) = normalized c ρ ∘ lift := by
  funext z; simp [normalized]

/-- A solution of the two-spine extension restricts to a top-prefix witness. -/
theorem witness_of_sat {ρ : Var (k + (2 * w.length + 2)) → Tree n}
    (hρ : Sat c ρ (twoSpineExtension c ϕ X Y w)) :
    Sat c (ρ ∘ Fin.castAdd _) ϕ ∧ covPrefTop w (normalized c (ρ ∘ Fin.castAdd _) X) ∧
      ¬ covPrefTop w (normalized c (ρ ∘ Fin.castAdd _) Y) := by
  have hM : Covariant.Sat (normalized c ρ) (fourSpineExtension c ϕ X Y w) :=
    (sat_iff_signed c ρ _).mp hρ
  rw [sat_iff_signed, normalized_comp_castAdd]
  refine ⟨(sat_rename lift _ _).mp fun l hl => hM _ (mem_extension.mpr (Or.inl hl)), ?_, ?_⟩
  · have h := lowerVar_le_trace hM false w.length le_rfl
    rw [List.take_length, lowerVar_zero, (hM _ top_mem : normalized c ρ _ = Tree.top)] at h
    exact (Tree.top_le_iff _).mp h
  · intro hy
    have h := lowerVar_le_trace hM true w.length le_rfl
    rw [List.take_length, lowerVar_zero] at h
    have hend : Tree.node (normalized c ρ ∘ endChildren c X Y w) ≤
        normalized c ρ (lowerVar c X Y w true w.length) := hM _ end_mem
    have hne := ne_bot_of_node_le (le_trans hend h)
    simp only [lowerRoot_true, ← flipV_lift, normalized_flipV] at hne
    exact hne ((covPrefBot_dual w _).mpr hy)

variable (c X Y w) in
/-- The canonical extension of an assignment `ρ`: old variables keep their value; fresh
spine variables read the trace of their normalized root oriented by the position sign;
fillers read bottom and top. -/
def extend (ρ : Var k → Tree n) (b : Var (k + (2 * w.length + 2))) : Tree n :=
  match BaseVar.ofVar b with
  | .old v => ρ v
  | .pos s j =>
    Tree.normalize c (spineSign c X Y w s (j.val + 1))
      (trace (normalized c ρ (lowerRoot X Y s)) (w.take (j.val + 1)))
  | .fill false => Tree.bot
  | .fill true => Tree.top

private theorem extend_lift (ρ : Var k → Tree n) (z : Var (2 * k)) :
    normalized c (extend c X Y w ρ) (lift z) = normalized c ρ z := by
  simp [normalized, extend]

private theorem extend_lowerVar (ρ : Var k → Tree n) (s : Bool) {j : ℕ} (hj : j ≤ w.length) :
    normalized c (extend c X Y w ρ) (lowerVar c X Y w s j) =
      trace (normalized c ρ (lowerRoot X Y s)) (w.take j) := by
  by_cases h0 : 0 < j
  · simp only [normalized, extend, ofVar_base_lowerVar ⟨h0, hj⟩, sign_lowerVar]
    rw [show j - 1 + 1 = j by omega, normalize_involutive]
  · obtain rfl : j = 0 := by omega
    rw [lowerVar_zero, extend_lift]; rfl

private theorem extend_botFiller (ρ : Var k → Tree n) (q : Bool) :
    normalized c (extend c X Y w ρ) (botFiller w q) = Tree.bot := by
  cases q <;> simp [normalized, extend]

/-- A lower link holds when the next position follows the trace and the fillers are `⊥`. -/
private theorem node_le_of_descend {ρ : Var (2 * (k + (2 * w.length + 2))) → Tree n}
    {a : Fin n → Var (2 * (k + (2 * w.length + 2)))}
    {t : Tree n} {i : Fin n} (ht : t ≠ Tree.bot) (hi : ρ (a i) = descend t i)
    (ho : ∀ i', i' ≠ i → ρ (a i') = Tree.bot) : Tree.node (ρ ∘ a) ≤ t := by
  rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨b, rfl⟩
  · exact absurd rfl ht
  · exact Tree.le_top _
  · rw [Tree.node_le_node_iff]
    intro i'
    by_cases h : i' = i
    · subst h; simp [hi]
    · simp [ho i' h]

/-- A top-prefix witness extends to a solution of the two-spine extension. -/
theorem extend_sat {ρ : Var k → Tree n} (hρ : Sat c ρ ϕ) (hx : covPrefTop w (normalized c ρ X))
    (hy : ¬ covPrefTop w (normalized c ρ Y)) :
    Sat c (extend c X Y w ρ) (twoSpineExtension c ϕ X Y w) := by
  have hroot (s : Bool) : trace (normalized c ρ (lowerRoot X Y s)) w ≠ Tree.bot := by
    cases s
    · rw [lowerRoot_false, show trace _ w = Tree.top from hx]; exact Tree.top_ne_bot
    · rw [lowerRoot_true, normalized_flipV]
      exact fun h => hy ((covPrefBot_dual w _).mp h)
  have hcut (s : Bool) (j : ℕ) :
      trace (normalized c ρ (lowerRoot X Y s)) (w.take j) ≠ Tree.bot := by
    intro h
    apply hroot s
    rw [← List.take_append_drop j w, trace_append, h, trace_bot]
  have hhalf (l) (hl : LowerHalf c X Y w l) :
      Covariant.holds (normalized c (extend c X Y w ρ)) l := by
    rcases hl with ⟨s, j, hj, rfl⟩ | rfl | rfl | ⟨q, rfl⟩
    · change Tree.node (_ ∘ _) ≤ _
      rw [extend_lowerVar ρ s hj.le]
      refine node_le_of_descend (i := w[j]) (hcut s j) ?_ fun i' hi' => ?_
      · rw [linkChildren_self, extend_lowerVar ρ s (by omega),
          List.take_succ_eq_append_getElem hj, trace_snoc]
      · rw [linkChildren_of_ne hi', extend_botFiller]
    · change normalized c (extend c X Y w ρ) _ = Tree.top
      rw [extend_lowerVar ρ false le_rfl, List.take_length]
      exact hx
    · change Tree.node (_ ∘ _) ≤ _
      rw [extend_lowerVar ρ true le_rfl, List.take_length]
      have he : normalized c (extend c X Y w ρ) ∘ endChildren c X Y w = fun _ => Tree.bot :=
        funext fun _ => extend_botFiller ρ _
      rw [he]
      rcases (trace (normalized c ρ (lowerRoot X Y true)) w).eq_bot_or_eq_top_or_node with
        hb | ht | ⟨b, hb⟩
      · exact absurd hb (hroot true)
      · rw [ht]; exact Tree.le_top _
      · rw [hb, Tree.node_le_node_iff]; intro _; exact Tree.bot_le _
    · exact extend_botFiller ρ q
  rw [sat_iff_signed]
  intro l hl
  rcases mem_extension.mp hl with h | h | h
  · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp h
    rw [Lit.holds_rename, show normalized c (extend c X Y w ρ) ∘ lift = normalized c ρ from
      funext (extend_lift ρ)]
    exact (sat_iff_signed c ρ ϕ).mp hρ _ hl'
  · exact hhalf l h
  · exact (holds_dualFlip_normalized c _ l).mp (hhalf _ h)

/-- A top-prefix witness exists exactly when the four-spine extension has no label clash. -/
theorem witness_iff_not_labelClash :
    (∃ ρ, Sat c ρ ϕ ∧ covPrefTop w (normalized c ρ X) ∧ ¬ covPrefTop w (normalized c ρ Y)) ↔
      ¬ LabelClash (fourSpineExtension c ϕ X Y w) := by
  rw [fourSpineExtension, ← satisfiable_iff_signed_not_labelClash]
  exact ⟨fun ⟨ρ, hρ, hx, hy⟩ => ⟨_, extend_sat hρ hx hy⟩, fun ⟨ρ, hρ⟩ => ⟨_, witness_of_sat hρ⟩⟩

end DeciNSSE.Spine
