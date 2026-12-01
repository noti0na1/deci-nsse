import DeciNSSE.Constraints.Basic

/-! # Signed translation of variance

Each variable has positive and negative coordinates. Normalization turns
variance constraints into a covariant system on these doubled variables: a
variance assignment solves a system exactly when its two normalizations solve
the signed translation.

## Main declarations

- `sv`, `base`, `sign`, `signed_ext`: signed variables, their base variables, and signs.
- `signedLit`, `signed`: the signed translation of a literal and of a system.
- `normalized`: the signed assignment of the two normalizations of a variance assignment.
- `sat_iff_signed`: a variance assignment solves a system exactly when its normalized
  assignment solves the signed translation.
-/

namespace DeciNSSE

variable {n k : ℕ}

/-- The positive block comes first, followed by the negative block. -/
def sv (u : Var k) (p : Bool) : Var (2 * k) :=
  ⟨if p then k + u.val else u.val, by cases p <;> simp <;> omega⟩

/-- The original variable underlying a signed coordinate. -/
def base (z : Var (2 * k)) : Var k :=
  if h : z.val < k then ⟨z.val, h⟩ else ⟨z.val - k, by omega⟩

/-- The polarity bit of a signed coordinate. -/
def sign (z : Var (2 * k)) : Bool := if z.val < k then false else true

@[simp] theorem base_sv (u : Var k) (p : Bool) : base (sv u p) = u := by
  cases p <;> apply Fin.ext <;> simp [base, sv, u.isLt, show ¬ k + u.val < k by omega]

@[simp] theorem sign_sv (u : Var k) (p : Bool) : sign (sv u p) = p := by
  cases p <;> simp [sign, sv, u.isLt, show ¬ k + u.val < k by omega]

@[simp] theorem sv_base_sign (z : Var (2 * k)) : sv (base z) (sign z) = z := by
  apply Fin.ext
  by_cases h : z.val < k
  · simp [sv, base, sign, h]
  · simp [sv, base, sign, h]; omega

theorem sv_cases (z : Var (2 * k)) : ∃ u p, z = sv u p :=
  ⟨base z, sign z, (sv_base_sign z).symm⟩

/-- Two signed variables are equal iff their base variables and signs agree. -/
theorem signed_ext {a b : Var (2 * k)} (hb : base a = base b) (hs : sign a = sign b) : a = b := by
  rw [← sv_base_sign a, ← sv_base_sign b, hb, hs]

/-- Each original literal contributes its positive and negative covariant forms. -/
def signedLit (c : Fin n → Bool) : Lit n k → ConstraintSystem n (2 * k)
  | .leF u a => [.leF (sv u false) (fun i => sv (a i) (c i)),
      .fLe (fun i => sv (a i) (!(c i))) (sv u true)]
  | .fLe a u => [.fLe (fun i => sv (a i) (c i)) (sv u false),
      .leF (sv u true) (fun i => sv (a i) (!(c i)))]
  | .eqBot u => [.eqBot (sv u false), .eqTop (sv u true)]
  | .eqTop u => [.eqTop (sv u false), .eqBot (sv u true)]

/-- Translate each literal to its positive and negative covariant forms. -/
def signed (c : Fin n → Bool) (ϕ : ConstraintSystem n k) : ConstraintSystem n (2 * k) :=
  ϕ.flatMap (signedLit c)

theorem mem_signed {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {l : Lit n k} (hl : l ∈ ϕ)
    {m : Lit n (2 * k)} (hm : m ∈ signedLit c l) : m ∈ signed c ϕ :=
  List.mem_flatMap.mpr ⟨l, hl, hm⟩

@[simp] theorem sat_signed_iff (c : Fin n → Bool) (A : Var (2 * k) → Tree n)
    (ϕ : ConstraintSystem n k) :
    Covariant.Sat A (signed c ϕ) ↔ ∀ l ∈ ϕ, Covariant.Sat A (signedLit c l) := by
  constructor
  · intro h l hl m hm
    exact h m (List.mem_flatMap.mpr ⟨l, hl, hm⟩)
  · intro h m hm
    obtain ⟨l, hl, hm⟩ := List.mem_flatMap.mp hm
    exact h l hl m hm

/-- The signed valuation induced by a tree valuation via variance normalization. -/
def normalized (c : Fin n → Bool) (ρ : Var k → Tree n) (z : Var (2 * k)) : Tree n :=
  Tree.normalize c (sign z) (ρ (base z))

@[simp] theorem normalized_sv (c : Fin n → Bool) (ρ : Var k → Tree n) (u : Var k) (p : Bool) :
    normalized c ρ (sv u p) = Tree.normalize c p (ρ u) := by simp [normalized]

theorem holds_iff_signedLit (c : Fin n → Bool) (ρ : Var k → Tree n) (l : Lit n k) :
    Lit.holds c ρ l ↔ Covariant.Sat (normalized c ρ) (signedLit c l) := by
  cases l <;> simp [signedLit, Covariant.Sat, Covariant.holds, Lit.holds,
    treeLe_iff_normalize, Function.comp_def, ← dual_node]

/-- A valuation satisfies `ϕ` under variance `c` iff its normalized signed valuation
satisfies `signed c ϕ` covariantly. -/
theorem sat_iff_signed (c : Fin n → Bool) (ρ : Var k → Tree n) (ϕ : ConstraintSystem n k) :
    Sat c ρ ϕ ↔ Covariant.Sat (normalized c ρ) (signed c ϕ) := by
  simp only [sat_signed_iff, Sat, holds_iff_signedLit]

/-- Every variance solution gives a covariant solution of the signed translation. -/
theorem sat_implies_signed_sat (c : Fin n → Bool) (ϕ : ConstraintSystem n k)
    (h : Satisfiable c ϕ) : ∃ A, Covariant.Sat A (signed c ϕ) := by
  obtain ⟨ρ, hs⟩ := h
  exact ⟨normalized c ρ, (sat_iff_signed c ρ ϕ).mp hs⟩

end DeciNSSE
