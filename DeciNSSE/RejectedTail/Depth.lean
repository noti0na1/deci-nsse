import Mathlib.Data.Set.Finite.Lemmas
import DeciNSSE.Holes.CoreOccurrences
import DeciNSSE.Holes.Hierarchy.Reader
import DeciNSSE.RejectedTail.DepthCount

/-! # Ordinary core geometry

Ordinary cores form a nested family of finite sets whose successive elements
are strict earlier occurrences of the terminal suffix.

## Main declarations

- `cores_succ_subset`, `cores_anti`, `cores_greatest`, `core_occurrence`:
  nesting and occurrence geometry of ordinary cores.
- `mem_support_iff`: reader support as the state image of ordinary cores.

The declarations are in the namespace `DeciNSSE.RejectedTail`.
-/

namespace DeciNSSE.RejectedTail
open LetteredHierarchy Supports HierarchyDepth Cores CoreOccurrences

section Geometry
variable {α : Type*} [DecidableEq α] [Inhabited α] {w : List α}

/-- Ordinary cores nest. -/
theorem cores_succ_subset (hw : w ≠ []) (j : ℕ) :
    ordinaryCores w (j + 1) ⊆ ordinaryCores w j := by
  intro p hp
  obtain ⟨x, hx, _, hp⟩ := (corePos_succ_iff hw j p).mp hp
  exact ⟨x, by omega, hp⟩

/-- Nesting over arbitrary spans. -/
theorem cores_anti (hw : w ≠ []) {a b : ℕ} (hab : a ≤ b) :
    ordinaryCores w b ⊆ ordinaryCores w a := by
  induction b, hab using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ b hab ih => exact (cores_succ_subset hw b).trans ih

/-- Every nonempty set of ordinary core positions has a greatest element. -/
theorem cores_greatest (hw : w ≠ []) (j : ℕ) (hne : (ordinaryCores w j).Nonempty) :
    ∃ f, IsGreatest (ordinaryCores w j) f := by
  have hf : (ordinaryCores w j).Finite := ((Finset.range w.length).finite_toSet).subset (by
    rintro p ⟨x, hx, hp⟩
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (corePos_lt hw j x hx p hp)))
  obtain ⟨f, hf, hm⟩ := Set.exists_max_image (ordinaryCores w j) id hf hne
  exact ⟨f, hf, hm⟩

/-- Successor cores are strict earlier occurrences of the terminal suffix. -/
theorem core_occurrence (hw : w ≠ []) {j f p : ℕ}
    (hf : IsGreatest (ordinaryCores w j) f) (hp : p ∈ ordinaryCores w (j + 1)) :
    p < f ∧ w.drop f <+: w.drop p := by
  obtain ⟨r, hr, hl, hpre⟩ := (corePos_succ_iff_occurrence hw j p).mp hp
  have he : r = w.drop f := Option.some.inj (hr.symm.trans (rho_at_greatest hw hf))
  subst r
  simp only [List.length_drop] at hl
  exact ⟨by omega, hpre⟩

/-- Reader support is precisely the state image of ordinary cores. -/
theorem mem_support_iff {Q : Type*} [DecidableEq Q] (M : DFA α Q)
    (R : Q → Q → Prop) (T : Set Q) (hw : w ≠ []) (j : ℕ) (q : Q) :
    q ∈ supp (ofReader M R T) w j ↔
      ∃ p ∈ ordinaryCores w j, M.eval (w.take p) = q := by
  rw [mem_supp_iff_corePos _ hw]
  constructor
  · rintro ⟨x, hx, p, hp, hq⟩; exact ⟨p, ⟨x, hx, hp⟩, hq⟩
  · rintro ⟨p, ⟨x, hx, hp⟩, hq⟩; exact ⟨x, hx, p, hp, hq⟩
end Geometry

end DeciNSSE.RejectedTail
