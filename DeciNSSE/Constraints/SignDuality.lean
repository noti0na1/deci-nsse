import DeciNSSE.Constraints.PathBounds
import DeciNSSE.Constraints.Signed

/-! # Sign duality and sign coherence

Sign duality reverses a signed literal, exchanges its constants, and flips the
signs of its variables. The signed translation is both flip-closed and
sign-coherent: every constructor child carries its parent sign shifted by its
variance.

## Main declarations

- `SignDuality.flipV`, `SignDuality.dualFlip`, `SignDuality.FlipClosed`,
  `SignDuality.signed_flipClosed`: sign duality and flip-closure of `signed`.
- `SignDuality.derives_flip`, `SignDuality.lowerAt_flip`, `SignDuality.upperAt_flip`:
  closure and path bounds commute with sign duality.
- `SignDuality.SignCoherent`, `SignDuality.signed_signCoherent`: child signs shift
  by the constructor variance.
-/

namespace DeciNSSE.SignDuality

variable {n k : ℕ}

/-- Complement the sign of a signed variable: `u^p ↦ u^{1−p}`. -/
def flipV (z : Var (2 * k)) : Var (2 * k) := sv (base z) (!(sign z))

@[simp] theorem flipV_sv (u : Var k) (p : Bool) : flipV (sv u p) = sv u (!p) := by
  simp [flipV]

@[simp] theorem flipV_flipV (z : Var (2 * k)) : flipV (flipV z) = z := by
  obtain ⟨u, p, rfl⟩ := sv_cases z
  simp

theorem flipV_involutive : Function.Involutive (@flipV k) := flipV_flipV

theorem flipV_injective : Function.Injective (@flipV k) := flipV_involutive.injective

theorem eq_flipV_of_flipV_eq {a b : Var (2 * k)} (h : flipV a = b) : a = flipV b :=
  flipV_involutive.eq_iff.mp h

@[simp] theorem sign_flipV (z : Var (2 * k)) : sign (flipV z) = !(sign z) := by
  simp [flipV]

@[simp] theorem base_flipV (z : Var (2 * k)) : base (flipV z) = base z := by
  simp [flipV]

/-- `σ` on literals: reverse constructor literals, swap constants, and flip signs.
Child positions are preserved. -/
def dualFlip : Lit n (2 * k) → Lit n (2 * k)
  | .leF x a => .fLe (flipV ∘ a) (flipV x)
  | .fLe a x => .leF (flipV x) (flipV ∘ a)
  | .eqBot x => .eqTop (flipV x)
  | .eqTop x => .eqBot (flipV x)

@[simp] theorem dualFlip_dualFlip (l : Lit n (2 * k)) : dualFlip (dualFlip l) = l := by
  cases l <;> simp [dualFlip, Function.comp_def]

/-- A signed system is `σ`-closed when it contains the `σ`-image of each literal. -/
def FlipClosed (ψ : ConstraintSystem n (2 * k)) : Prop :=
  ∀ l ∈ ψ, dualFlip l ∈ ψ

/-- The signed translation is `σ`-closed: the two signed forms of each original literal
are `σ`-images of each other. -/
theorem signed_flipClosed (c : Fin n → Bool) (ϕ : ConstraintSystem n k) :
    FlipClosed (signed c ϕ) := by
  intro l hl
  obtain ⟨m, hm, hl⟩ := List.mem_flatMap.mp hl
  apply List.mem_flatMap.mpr
  refine ⟨m, hm, ?_⟩
  cases m <;> simp only [signedLit, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
  all_goals rcases hl with rfl | rfl <;> simp [dualFlip, Function.comp_def]

/-- `dualFlip` is an involution: `dualFlip l = m` iff `l = dualFlip m`. -/
theorem dualFlip_eq_iff {l m : Lit n (2 * k)} : dualFlip l = m ↔ l = dualFlip m :=
  ⟨fun h => by rw [← h, dualFlip_dualFlip], fun h => by rw [h, dualFlip_dualFlip]⟩

/-- Renaming the variables of a literal renames the bases of its signed forms. -/
theorem signedLit_rename {K : ℕ} (c : Fin n → Bool) (r : Var k → Var K) (l : Lit n k) :
    signedLit c (l.rename r) =
      (signedLit c l).map (Lit.rename fun z => sv (r (base z)) (sign z)) := by
  cases l <;> simp [signedLit, Lit.rename, Function.comp_def]

/-- A normalized assignment takes dual values at the two signs of a variable. -/
@[simp] theorem normalized_flipV (c : Fin n → Bool) (ρ : Var k → Tree n) (z : Var (2 * k)) :
    normalized c ρ (flipV z) = Tree.dual (normalized c ρ z) := by
  simp [normalized]

/-- A normalized assignment satisfies a signed literal exactly when it satisfies its dual. -/
theorem holds_dualFlip_normalized (c : Fin n → Bool) (ρ : Var k → Tree n) (l : Lit n (2 * k)) :
    Covariant.holds (normalized c ρ) (dualFlip l) ↔ Covariant.holds (normalized c ρ) l := by
  cases l <;> simp [dualFlip, Covariant.holds, Function.comp_def, ← dual_node]

section Exchange

variable {ψ : ConstraintSystem n (2 * k)}

/-- `σ` maps the closure rules to themselves with the endpoints reversed. -/
theorem derives_flip (hc : FlipClosed ψ) {u v : Var (2 * k)} (h : Derives ψ u v) :
    Derives ψ (flipV v) (flipV u) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih ih' => exact ih'.trans ih
  | decomp i hl _ hu ih => exact Derives.decomp i (hc _ hu) ih (hc _ hl)

/-- `σ` turns a lower path bound `x` of `y` into the upper path bound `σx` of `σy`. -/
theorem lowerAt_flip (hc : FlipClosed ψ) {π : List (Fin n)} {x y : Var (2 * k)}
    (h : LowerAt ψ π x y) : UpperAt ψ π (flipV y) (flipV x) := by
  induction h with
  | nil hd => exact .nil (derives_flip hc hd)
  | cons hl hd _ ih => exact .cons (derives_flip hc hd) (hc _ hl) ih

/-- `σ` turns an upper path bound `y` of `x` into the lower path bound `σy` of `σx`. -/
theorem upperAt_flip (hc : FlipClosed ψ) {π : List (Fin n)} {x y : Var (2 * k)}
    (h : UpperAt ψ π x y) : LowerAt ψ π (flipV y) (flipV x) := by
  induction h with
  | nil hd => exact .nil (derives_flip hc hd)
  | cons hd hl _ ih => exact .cons (hc _ hl) (derives_flip hc hd) ih

theorem lowerAt_flip_iff (hc : FlipClosed ψ) {π : List (Fin n)} {x y : Var (2 * k)} :
    UpperAt ψ π (flipV y) (flipV x) ↔ LowerAt ψ π x y :=
  ⟨fun h => by simpa using upperAt_flip hc h, lowerAt_flip hc⟩

end Exchange

/-- In every constructor literal, child `i` carries the parent sign shifted by `c i`. -/
def SignCoherent (c : Fin n → Bool) (ψ : ConstraintSystem n (2 * k)) : Prop :=
  (∀ u a, Lit.leF u a ∈ ψ → ∀ i, sign (a i) = Bool.xor (sign u) (c i)) ∧
    (∀ a u, Lit.fLe a u ∈ ψ → ∀ i, sign (a i) = Bool.xor (sign u) (c i))

theorem signed_signCoherent (c : Fin n → Bool) (ϕ : ConstraintSystem n k) :
    SignCoherent c (signed c ϕ) := by
  have hle : ∀ u a, Lit.leF u a ∈ signed c ϕ → ∀ i, sign (a i) = Bool.xor (sign u) (c i) := by
    intro u a h i
    obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp h
    cases l <;> simp [signedLit] at hl <;> obtain ⟨rfl, rfl⟩ := hl <;> simp
  refine ⟨hle, fun a u h i => ?_⟩
  have := hle (flipV u) (flipV ∘ a) (signed_flipClosed c ϕ _ h) i
  simp only [Function.comp_apply, sign_flipV] at this
  cases ha : sign (a i) <;> cases hu : sign u <;> cases hc : c i <;> simp_all

end DeciNSSE.SignDuality
