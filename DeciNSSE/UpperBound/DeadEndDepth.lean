import DeciNSSE.UpperBound.Dichotomy
import DeciNSSE.Reader.Hierarchy.Cores
import DeciNSSE.Reader.LabelReader

/-! # Canonical depth at a dead end

At a dead end of a label reader on `m` variables, each successive greatest ordinary core
of `w` separates a fresh lower variable that cannot recur at any strictly higher level.
Hence level `m + 1` has no ordinary cores, and the pure-word depth bound
`depth_le_of_ordinaryCores_empty` immediately yields `depth w ≤ 2 * m + 1`.

## Main declarations

- `UpperBound.reader_deadEnd_depth`: every nonempty dead-end word of a label reader on `m`
  variables has canonical depth at most `2 * m + 1`.
-/

namespace DeciNSSE.UpperBound

open LabelReader Hierarchy
open scoped List

variable {n m : ℕ} {ψ : ConstraintSystem n m} {X Y : Var m} {w : List (Fin n)}

private theorem top_successor
    (h : ((reader ψ X Y).eval w ∈ rejected ψ) ∧
      ∀ a, (reader ψ X Y).step ((reader ψ X Y).eval w) a ∉ rejected ψ)
    (empty : ∀ a, ((reader ψ X Y).eval (w ++ [a])).U = ∅) (a : Fin n) :
    ∃ z, LowerAt ψ (w ++ [a]) z Y ∧ Lit.eqTop z ∈ ψ := by
  classical
  have hr : ¬ Accept ψ ((reader ψ X Y).eval w) := h.1
  have hready : ¬ Ready ψ ((reader ψ X Y).eval w).U ((reader ψ X Y).eval w).L :=
    fun x => hr (Or.inr (Or.inl x))
  have hb : ((reader ψ X Y).eval w).readyLatched = false :=
    Bool.eq_false_iff.mpr (fun x => hr (Or.inl x))
  have hacc : Accept ψ ((reader ψ X Y).eval (w ++ [a])) := by
    rw [DFA.eval_append_singleton]
    exact Classical.not_not.mp (h.2 a)
  have hnext : ((reader ψ X Y).eval (w ++ [a])).readyLatched = false := by
    rw [DFA.eval_append_singleton, reader_step]; simp [hb, hready]
  unfold Accept Ready at hacc
  rw [hnext, empty a] at hacc
  simpa only [Bool.false_eq_true, Finset.notMem_empty, false_and, exists_false, false_or,
    and_false, or_false, mem_eval_L, mem_topVars] using hacc

private theorem no_top_prefix (h : (reader ψ X Y).eval w ∈ rejected ψ)
    {p : List (Fin n)} (hp : p <+: w) {z : Var m} (hz : LowerAt ψ p z Y) (ht : Lit.eqTop z ∈ ψ) :
    False := by
  apply (mem_rejected_iff w).mp h
  exact Or.inl ⟨p.length, hp.length_le, by
    rw [← List.prefix_iff_eq_take.mp hp]
    exact Or.inr (Or.inl ⟨z, hz, ht⟩)⟩

private theorem separating_variable (hw : w ≠ [])
    (h : (reader ψ X Y).eval w ∈ rejected ψ)
    (top : ∀ a, ∃ z, LowerAt ψ (w ++ [a]) z Y ∧ Lit.eqTop z ∈ ψ)
    {i f g : ℕ} (hf : IsGreatest (ordinaryCores hw i) f)
    (hg : IsGreatest (ordinaryCores hw (i + 1)) g) :
    ∃ v, LowerAt ψ (w.take f) v Y ∧
      ∀ j t, i < j → IsGreatest (ordinaryCores hw j) t → ¬ LowerAt ψ (w.take t) v Y := by
  obtain ⟨hgf, s, hs⟩ := core_occurrence hw hf hg.1
  have hfl : f < w.length := by
    obtain ⟨x, hx, hfx⟩ := hf.1
    exact corePos_lt hw i x hx f hfx
  cases s with
  | nil =>
    have he := congrArg List.length hs
    simp at he
    omega
  | cons a s =>
    obtain ⟨z, hz, hzT⟩ := top a
    have split : LowerAt ψ (w.take f ++ (w.drop f ++ [a])) z Y := by
      simpa [← List.append_assoc] using hz
    obtain ⟨v, hv, tail⟩ := LowerAt.factor split
    refine ⟨v, hv, ?_⟩
    intro j t hj ht hl
    have pref : w.drop g <+: w.drop t := by
      rcases Nat.eq_or_lt_of_le (show i + 1 ≤ j by omega) with he | he
      · subst j; rw [hg.unique ht]
      · exact (core_occurrence hw hg (cores_anti hw he ht.1)).2
    have prefixAt : w.drop f ++ [a] <+: w.drop t :=
      (show w.drop f ++ [a] <+: w.drop g from
        ⟨s, by simpa [List.append_assoc] using hs⟩).trans pref
    obtain ⟨rest, hrest⟩ := prefixAt
    apply no_top_prefix h (p := w.take t ++ (w.drop f ++ [a])) _ (tail.comp hl) hzT
    exact ⟨rest, by rw [List.append_assoc, hrest, List.take_append_drop]⟩

/-- A nonempty word ending at a dead end of a label reader on `m` variables has canonical
depth at most `2 * m + 1` when every one-letter continuation has empty upper image. -/
theorem reader_deadEnd_depth (hw : w ≠ [])
    (h : ((reader ψ X Y).eval w ∈ rejected ψ) ∧
      ∀ a, (reader ψ X Y).step ((reader ψ X Y).eval w) a ∉ rejected ψ)
    (empty : ∀ a, ((reader ψ X Y).eval (w ++ [a])).U = ∅) : depth w ≤ 2 * m + 1 := by
  classical
  have absent : ¬ (ordinaryCores hw (m + 1)).Nonempty := by
    intro present
    have greatest (i : Fin (m + 2)) : ∃ f, IsGreatest (ordinaryCores hw i.val) f :=
      cores_greatest hw i.val (present.mono (cores_anti hw (Nat.lt_succ_iff.mp i.isLt)))
    let f (i : Fin (m + 2)) : ℕ := (greatest i).choose
    have spec (i : Fin (m + 2)) : IsGreatest (ordinaryCores hw i.val) (f i) :=
      (greatest i).choose_spec
    have separate (i : Fin (m + 1)) := separating_variable hw h.1 (top_successor h empty)
      (spec i.castSucc) (spec i.succ)
    let var (i : Fin (m + 1)) : Var m := (separate i).choose
    have distinct {i j : Fin (m + 1)} (hlt : i < j) : var i ≠ var j := by
      intro he
      apply (separate i).choose_spec.2 j (f j.castSucc) hlt (spec j.castSucc)
      change LowerAt ψ (w.take (f j.castSucc)) (var i) Y
      rw [he]; exact (separate j).choose_spec.1
    have inj : Function.Injective var := by
      intro i j he
      rcases lt_trichotomy i j with hlt | heq | hgt
      exacts [(distinct hlt he).elim, heq, (distinct hgt he.symm).elim]
    have := Fintype.card_le_of_injective var inj
    simp [Var] at this
  have := depth_le_of_ordinaryCores_empty hw absent
  omega

end DeciNSSE.UpperBound
