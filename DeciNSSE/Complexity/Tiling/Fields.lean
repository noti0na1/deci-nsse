import DeciNSSE.Holes.Hierarchy.Expansion
import Mathlib.Tactic.ByContra

/-! # Comparisons between delimited fields

## Main declarations

- `clear_fields_iff` characterizes the absence of mismatched predecessor
  colors in two fields with a common delimiter and compatible continuations.
-/

namespace DeciNSSE.Complexity.Tiling
open CoAlignment LetteredHierarchy
open scoped List
variable {α : Type*}

/-- The color of a cut is the preceding letter, with `none` as the sentinel at the start of the
field. -/
def cutColor (w : List α) : ℕ → Option α
  | 0 => none
  | j + 1 => w[j]?

/-- A comparison between cuts in two specified fields whose preceding colors differ. Cut zero of
either field carries the field-start sentinel `none`. -/
def mismatch (w : List α) (s e : ℕ) (a b : List α) (skipStart : Bool) : Prop :=
  ∃ i ≤ a.length, ∃ j ≤ b.length, (skipStart = true → 0 < i) ∧
    IsComp w (s + i) (e + j) ∧ cutColor a i ≠ cutColor b j

private def Aligned (a b : List α) (skip : Bool) : Prop :=
  ∀ x y z, x ++ z = a → y ++ z = b → (skip = true → x ≠ []) → x.getLast? = y.getLast?

private theorem aligned_iff (a b : List α) (skip : Bool) :
    Aligned a b skip ↔ if skip then a <:+ b else a = b := by
  constructor
  · intro clear
    induction a using List.reverseRecOn generalizing b with
    | nil =>
      cases skip with
      | true => exact List.nil_suffix
      | false =>
        have he := clear [] b [] rfl (by simp) (by simp)
        exact (List.getLast?_eq_none_iff.mp he.symm).symm
    | append_singleton a c ih =>
      have hlast := clear (a ++ [c]) b [] (by simp) (by simp) (by simp)
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton] at hlast
      obtain ⟨b', rfl⟩ := List.getLast?_eq_some_iff.mp hlast.symm
      have clear' : Aligned a b' skip := fun x y z hx hy hne =>
        clear x y (z ++ [c]) (by simp [← List.append_assoc, hx])
          (by simp [← List.append_assoc, hy]) hne
      have hrec := ih b' clear'
      cases skip with
      | true =>
        obtain ⟨p, hp⟩ := hrec
        exact ⟨p, by simp [← List.append_assoc, hp]⟩
      | false => exact congrArg (· ++ [c]) hrec
  · cases skip with
    | false =>
      intro he; simp only [Bool.false_eq_true, ite_false] at he
      rintro x y z hx hy _
      exact congrArg _ (List.append_cancel_right ((hx.trans he).trans hy.symm))
    | true =>
      rintro ⟨p, hp⟩ x y z hx hy nonempty
      have hxy : p ++ x = y := List.append_cancel_right (by rw [List.append_assoc, hx, hp, hy])
      rw [← hxy, List.getLast?_append_of_ne_nil _ (nonempty rfl)]

private theorem cutColor_append (p s : List α) : cutColor (p ++ s) p.length = p.getLast? := by
  obtain rfl | ⟨q, a, rfl⟩ := List.eq_nil_or_concat' p
  · rfl
  · simp [cutColor, List.append_assoc]

/-- The color at cut `j` equals the last letter of the prefix of length `j`. -/
theorem cutColor_eq_getLast?_take (w : List α) {j : ℕ} (hj : j ≤ w.length) :
    cutColor w j = (w.take j).getLast? := by
  have h := cutColor_append (w.take j) (w.drop j)
  rwa [List.take_append_drop, List.length_take_of_le hj] at h

/-- Absence of color mismatches authenticates a suffix when the earlier field's start cut is
skipped, and equality when both start cuts carry the sentinel. -/
theorem clear_fields_iff {w u v a b tail rest : List α} {d : α}
    (h₁ : w = u ++ (a ++ d :: rest)) (h₂ : w = v ++ (b ++ d :: tail))
    (order : u.length + a.length < v.length) (ha : d ∉ a) (hb : d ∉ b) (ht : tail <+: rest)
    (skip : Bool) :
    (¬ mismatch w u.length v.length a b skip) ↔ if skip then a <:+ b else a = b := by
  rw [← aligned_iff]
  have compare (i j : ℕ) (hi : i ≤ a.length) (hj : j ≤ b.length) :
      IsComp w (u.length + i) (v.length + j) ↔ a.drop i = b.drop j := by
    have hu : w.drop (u.length + i) = a.drop i ++ d :: rest := by
      rw [h₁, List.drop_length_add_append, List.drop_append_of_le_length hi]
    have hv : w.drop (v.length + j) = b.drop j ++ d :: tail := by
      rw [h₂, List.drop_length_add_append, List.drop_append_of_le_length hj]
    have hs : u.length + i < v.length + j := by omega
    have he : v.length + j ≤ w.length := by rw [h₂]; simp; omega
    simp only [IsComp, hs, he, true_and, hu, hv]
    rw [mark_prefix_iff (fun hm => hb (List.mem_of_mem_drop hm))
      (fun hm => ha (List.mem_of_mem_drop hm))]
    simp [ht, eq_comm]
  constructor
  · intro clear x y z hx hy hs
    have hi : x.length ≤ a.length := by rw [← hx]; simp
    have hj : y.length ≤ b.length := by rw [← hy]; simp
    have hc := (compare _ _ hi hj).mpr (by rw [← hx, ← hy]; simp)
    by_contra ne
    apply clear
    refine ⟨x.length, hi, y.length, hj, fun h => List.length_pos_iff.mpr (hs h), hc, ?_⟩
    simpa only [← hx, ← hy, cutColor_append] using ne
  · rintro h ⟨i, hi, j, hj, hs, hc, ne⟩
    have eq := (compare _ _ hi hj).mp hc
    let x := a.take i
    let y := b.take j
    have hx : x ++ a.drop i = a := List.take_append_drop ..
    have hy : y ++ a.drop i = b := by rw [eq]; exact List.take_append_drop ..
    have hxi : x.length = i := by simp [x, hi]
    have hyj : y.length = j := by simp [y, hj]
    have c := h x y _ hx hy (fun h => List.length_pos_iff.mp (hxi.symm ▸ hs h))
    apply ne
    calc
      cutColor a i = x.getLast? := by simpa only [hx, hxi] using cutColor_append x (a.drop i)
      _ = y.getLast? := c
      _ = cutColor b j := by simpa only [hy, hyj] using (cutColor_append y (a.drop i)).symm

end DeciNSSE.Complexity.Tiling
