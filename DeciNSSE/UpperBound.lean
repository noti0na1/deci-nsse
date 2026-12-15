import DeciNSSE.UpperBound.Decision

/-! # The NSSE upper bound and bounded path search

The paper and its standalone note share `paper/sections/upper-bound.tex`.
The proof combines signed path relations with the word lemmas in `DeciNSSE.Shortening`.
`checks_iff_seeds` gives the path criterion. `Forward.avoids` proves that closing
the table preserves consistency and the separation of the query roots.
The complexity argument uses the polynomial path check (`checkPath_iff`)
and the three bounded characterizations
(`not_entails_iff_bounded`, `not_entailsReg_iff_bounded`, `not_entailsFin_iff_bounded`).
`DeciNSSE.Main` uses this search for all three decisions. The certifying solver
also uses it as a fallback.
-/

namespace DeciNSSE.UpperBound

variable {n k : ℕ}

section Search

variable (test blocked : Word n → Bool)

/-- Extend the live words by one letter. Dropping a word is justified by
the `live` hypothesis of `search_iff`. -/
private def children (ws : List (Word n)) : List (Word n) :=
  ws.flatMap fun w =>
    if blocked w then [] else (List.finRange n).map fun i => w ++ [i]

/-- Search by increasing length, keeping only the current frontier. Return
the first witness so the solver never has to search for a refutation twice. -/
def search : ℕ → List (Word n) → Option (Word n)
  | 0, ws => ws.find? test
  | b + 1, ws =>
    if ws.isEmpty then none else
    match ws.find? test with
    | some w => some w
    | none => search b (children blocked ws)

theorem search_sound {b : ℕ} {ws : List (Word n)} {v : Word n}
    (h : search test blocked b ws = some v) : test v = true := by
  induction b generalizing ws with
  | zero => exact List.find?_some h
  | succ b ih =>
    rw [search] at h
    split at h
    · contradiction
    split at h
    · cases h; exact List.find?_some (by assumption)
    · exact ih h

/-- Completeness only requires that pruning never discards a passing extension. -/
theorem search_iff (live : ∀ u v, test (u ++ v) = true → blocked u = false)
    (b : ℕ) (ws : List (Word n)) :
    (search test blocked b ws).isSome = true ↔
      ∃ w ∈ ws, ∃ v, test (w ++ v) = true ∧ v.length ≤ b := by
  induction b generalizing ws with
  | zero => simp [search, List.isSome_find?, List.any_eq_true]
  | succ b ih =>
    rw [search]
    split
    · rename_i empty; simp [List.isEmpty_iff.mp empty]
    cases found : ws.find? test with
    | some w =>
      exact iff_of_true rfl ⟨w, List.mem_of_find?_eq_some found, [],
        by simpa using List.find?_some found, by simp⟩
    | none =>
      rw [ih]
      constructor
      · rintro ⟨u, hu, v, hit, len⟩
        obtain ⟨w, hw, hu⟩ := List.mem_flatMap.mp hu
        split at hu
        · contradiction
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
        exact ⟨w, hw, i :: v, by simpa using hit, Nat.succ_le_succ len⟩
      · rintro ⟨w, hw, (_ | ⟨i, v⟩), hit, len⟩
        · exact (List.find?_eq_none.mp found w hw (by simpa using hit)).elim
        · refine ⟨w ++ [i], List.mem_flatMap.mpr ⟨w, hw, ?_⟩, v, by simpa using hit,
            Nat.le_of_succ_le_succ len⟩
          simp [live _ _ hit]

end Search

/-- Search both sides together, including the empty word at arity zero. -/
def hasPath (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) : Bool :=
  (search (fun w => sideB c ϕ x y .left w || sideB c ϕ x y .right w)
    (fun _ => false) (bound k) [[]]).isSome

theorem hasPath_iff (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) :
    hasPath c ϕ x y = true ↔ Certificate c ϕ x y := by
  rw [hasPath, search_iff _ _ (fun _ _ _ => rfl)]
  simp only [List.mem_singleton, exists_eq_left, List.nil_append, Bool.or_eq_true, Certificate]
  constructor
  · rintro ⟨v, h | h, hl⟩
    · exact ⟨.left, v, h, hl⟩
    · exact ⟨.right, v, h, hl⟩
  · rintro ⟨θ, v, h, hl⟩
    exact ⟨v, by cases θ <;> simp [h], hl⟩

end DeciNSSE.UpperBound
