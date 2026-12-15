import Mathlib.Data.List.Infix

/-! # Decoding words with a reserved delimiter

Splitting at a letter absent from the data preserves and reflects prefixes.
The shortening induction uses this for blocks and the lower bounds use it
for fields in a witness word.
-/

namespace DeciNSSE.Words

open scoped List

variable {Γ : Type*}

/-- Expand a block word by terminating every block with the marker `ℓ`. -/
def expand (ℓ : Γ) (v : List (List Γ)) : List Γ := v.flatMap (· ++ [ℓ])

@[simp] theorem expand_nil (ℓ : Γ) : expand ℓ [] = [] := rfl

@[simp] theorem expand_cons (ℓ : Γ) (X : List Γ) (v : List (List Γ)) :
    expand ℓ (X :: v) = X ++ ℓ :: expand ℓ v := by
  simp [expand]

@[simp] theorem expand_append (ℓ : Γ) (v w : List (List Γ)) :
    expand ℓ (v ++ w) = expand ℓ v ++ expand ℓ w := by
  simp [expand]

/-- Words `y ++ a :: X` and `y' ++ a :: Y` with `a` in neither `y` nor `y'` compare
through their first `a`: `y = y'` and `X <+: Y`. -/
theorem mark_prefix_iff {a : Γ} {X Y : List Γ} : ∀ {y y' : List Γ}, a ∉ y → a ∉ y' →
    (y ++ a :: X <+: y' ++ a :: Y ↔ y = y' ∧ X <+: Y)
  | [], [], _, _ => by simp
  | [], b :: y', _, hy' => by
      simp only [List.nil_append, List.cons_append, List.cons_prefix_cons, List.nil_eq,
        reduceCtorEq, false_and, iff_false, not_and]
      rintro rfl
      exact absurd List.mem_cons_self hy'
  | b :: y, [], hy, _ => by
      simp only [List.nil_append, List.cons_append, List.cons_prefix_cons, reduceCtorEq,
        false_and, iff_false, not_and]
      rintro rfl
      exact absurd List.mem_cons_self hy
  | b :: y, b' :: y', hy, hy' => by
      simp only [List.cons_append, List.cons_prefix_cons, List.cons.injEq]
      rw [mark_prefix_iff (fun h => hy (List.mem_cons_of_mem _ h))
        (fun h => hy' (List.mem_cons_of_mem _ h))]
      tauto

/-- Marker-terminated expansion preserves and reflects prefixes. -/
theorem expand_prefix_iff {ℓ : Γ} : ∀ {a b : List (List Γ)},
    (∀ X ∈ a, ℓ ∉ X) → (∀ X ∈ b, ℓ ∉ X) →
    (expand ℓ a <+: expand ℓ b ↔ a <+: b)
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | X :: a, Y :: b, ha, hb => by
      rw [expand_cons, expand_cons, mark_prefix_iff (ha X List.mem_cons_self)
        (hb Y List.mem_cons_self), List.cons_prefix_cons,
        expand_prefix_iff (fun Z hZ => ha Z (List.mem_cons_of_mem _ hZ))
          (fun Z hZ => hb Z (List.mem_cons_of_mem _ hZ))]

end DeciNSSE.Words
