import DeciNSSE.Data.Delimited
import DeciNSSE.Shortening.Products

/-! # Block encoding at the last letter lowers the height of suffix (border) chains

Keep the initial block separate. The remaining blocks form the block encoding
for the induction, with no change in the set of possible weights. -/

namespace DeciNSSE.Shortening

open Words
open scoped List

variable {Γ M : Type*}

/-- Count strict steps in a prefix chain of suffixes (for nonempty `w`, one plus
the maximum number of nontrivial borders of any suffix of `w`). -/
def HeightLE (w : List Γ) (d : ℕ) : Prop :=
  ∀ (n : ℕ) (s : ℕ → List Γ), (∀ i ≤ n, s i <:+ w) →
    (∀ i < n, s i <+: s (i + 1) ∧ s i ≠ s (i + 1)) → n ≤ d

theorem HeightLE.zero {w : List Γ} (h : HeightLE w 0) : w = [] := by
  by_contra hw
  apply Nat.not_succ_le_zero 0
  apply h 1 (fun i => if i = 0 then [] else w)
  · intro i _; split <;> simp
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp [Ne.symm hw]

/-- Read a block with its preceding marker when multiplying weights. -/
def shift (c : Γ) (b : List (List Γ)) := b.flatMap (c :: ·)

/-- Each block excludes the marker used to terminate it. -/
def Avoids (c : Γ) (b : List (List Γ)) := ∀ x ∈ b, c ∉ x

variable {b t : List (List Γ)} {c : Γ} {x y : List Γ}

@[simp] theorem shift_append (c : Γ) (b t : List (List Γ)) :
    shift c (b ++ t) = shift c b ++ shift c t := List.flatMap_append

theorem shift_last (c : Γ) (b : List (List Γ)) :
    shift c b ++ [c] = c :: expand c b := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    change (c :: x ++ shift c b) ++ [c] = _
    simp only [List.cons_append, List.append_assoc, ih, expand_cons]

theorem shifted {μ : List Γ → M} (hμ : Congruent μ) (c : Γ) : Congruent (μ ∘ shift c) := by
  intro s t u v h₁ h₂
  simp only [Function.comp_apply, shift_append]
  exact hμ h₁ h₂

theorem split_last (w : List Γ) (c : Γ) :
    ∃ x b, w ++ [c] = expand c (x :: b) ∧ Avoids c (x :: b) := by
  classical
  induction w with
  | nil => exact ⟨[], [], rfl, by simp [Avoids]⟩
  | cons a w ih =>
    obtain ⟨x, b, he, ha⟩ := ih
    by_cases h : a = c
    · subst a
      refine ⟨[], x :: b, by simp [he], ?_⟩
      simpa [Avoids] using ha
    · refine ⟨a :: x, b, by simp [he], ?_⟩
      simpa [Avoids, Ne.symm h] using ha

/-- A chain of block suffixes lifts to a longer chain by prepending the marker. -/
theorem HeightLE.blocks {d : ℕ} (h : HeightLE (expand c (x :: b)) (d + 1))
    (ha : Avoids c (x :: b)) : HeightLE b d := by
  intro n s hs hl
  let f : ℕ → List Γ := fun i => c :: expand c (s i)
  have suf (i) (hi : i ≤ n) : f i <:+ expand c (x :: b) := by
    obtain ⟨a, ea⟩ := hs i hi
    refine ⟨x ++ shift c a, ?_⟩
    rw [ea.symm, expand_cons, expand_append, List.append_assoc]
    dsimp only [f]
    rw [← List.singleton_append (x := c) (l := expand c (s i)),
      ← List.append_assoc (shift c a), shift_last, List.cons_append]
  have aux (i) (hi : i ≤ n) : Avoids c (s i) :=
    fun y hy => ha y (List.mem_cons_of_mem _ ((hs i hi).subset hy))
  suffices n + 1 ≤ d + 1 by omega
  apply h _ (Nat.casesOn · [] f)
  · rintro (_ | i) hi
    · exact List.nil_suffix
    · exact suf i (by omega)
  · rintro (_ | i) hi
    · exact ⟨List.nil_prefix, by simp [f]⟩
    · obtain ⟨hp, hn⟩ := hl i (by omega)
      have hp' : expand c (s i) <+: expand c (s (i + 1)) := by
        obtain ⟨u, hu⟩ := hp
        exact ⟨expand c u, by rw [← expand_append, hu]⟩
      change c :: expand c (s i) <+: c :: expand c (s (i + 1)) ∧ _ ≠ _
      refine ⟨by simpa using hp', fun he => hn ?_⟩
      have hback : s (i + 1) <+: s i := (expand_prefix_iff (aux _ (by omega)) (aux _ (by omega))).mp
        (by rw [List.cons.inj he |>.2])
      exact hp.eq_of_length (le_antisymm hp.length_le hback.length_le)

end DeciNSSE.Shortening
