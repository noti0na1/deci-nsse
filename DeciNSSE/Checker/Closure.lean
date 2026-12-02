import DeciNSSE.Checker.BitSet
import Mathlib.Data.Fintype.Card

/-! # Saturation of a bit matrix

Computes the reflexive, transitive, constructor-decomposition closure of a flat
constraint system as a `Table k (BitVec k)` using linear-time pre-bucketed
decomposition tables (`lowerSources` and `upperTargets`) and zero-allocation
bitwise `image` steps.

## Main declarations

- `Checker.Rows`, `Checker.relation`: bit-matrix representation of a binary relation.
- `Checker.closeRows`, `Checker.closeRows_spec`: bit-matrix saturation, proved equal
  to `Saturation.saturate (Closure.expand ϕ)`.
- `Checker.derivedRows`, `Checker.derivedRows_spec`, `Checker.bit_derivedRows`:
  packed variable closure of a system.
-/

namespace DeciNSSE.Checker

open BitSet

variable {n k : ℕ}

/-- A `k × k` Boolean matrix stored as an array of bit-vector rows. -/
abbrev Rows (k : ℕ) := Table k (BitVec k)

/-- Decode a bit matrix as a finite relation. -/
def relation (s : Rows k) : Finset (Var k × Var k) :=
  Finset.univ.filter fun p => (s p.1)[p.2.val]

@[simp] theorem mem_relation (s : Rows k) (x y : Var k) :
    (x, y) ∈ relation s ↔ (s x)[y.val] = true := by simp [relation]

/-- For each lower literal `f(a) ≤ u` and child index `i`, record `(u, i)` under `a i`. -/
def lowerSources (ϕ : ConstraintSystem n k) : Table k (List (Var k × Fin n)) :=
  scatterCons ((lowerLits ϕ).flatMap fun l => (List.finRange n).map fun i => (l.1 i, (l.2, i)))

theorem mem_lowerSources (ϕ : ConstraintSystem n k) (x u : Var k) (i : Fin n) :
    (u, i) ∈ lowerSources ϕ x ↔ ∃ a, Lit.fLe a u ∈ ϕ ∧ a i = x := by
  simp only [lowerSources, mem_scatterCons, List.mem_flatMap, List.mem_map, List.mem_finRange,
    true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, u'⟩, hl, j, rfl, rfl, rfl⟩
    exact ⟨a, (mem_lowerLits ..).mp hl, rfl⟩
  · rintro ⟨a, hl, rfl⟩
    exact ⟨(a, u), (mem_lowerLits ..).mpr hl, i, rfl, rfl, rfl⟩

/-- For each child index `i` and upper root `v`, the mask of all `b i` with `v ≤ f(b) ∈ ϕ`. -/
def upperTargets (ϕ : ConstraintSystem n k) : Table n (Rows k) :=
  table fun i => scatterOr ((upperLits ϕ).map fun u => (u.1, singleton (u.2 i)))

theorem bit_upperTargets (ϕ : ConstraintSystem n k) (i : Fin n) (v y : Var k) :
    (upperTargets ϕ i v)[y.val] = true ↔ ∃ b, Lit.leF v b ∈ ϕ ∧ b i = y := by
  simp only [upperTargets, table_eq, bit_scatterOr, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨⟨v', b⟩, hu, rfl, rfl⟩, hy⟩
    exact ⟨b, (mem_upperLits ..).mp hu, (bit_singleton ..).mp hy⟩
  · rintro ⟨b, hu, rfl⟩
    exact ⟨singleton (b i), ⟨(v, b), (mem_upperLits ..).mpr hu, rfl, rfl⟩,
      (bit_singleton ..).mpr rfl⟩

/-- One simultaneous closure round using pre-bucketed decomposition tables. -/
def expandRows (ls : Table k (List (Var k × Fin n))) (ut : Table n (Rows k))
    (s : Rows k) : Rows k :=
  table fun x =>
    s x ||| singleton x ||| image s (s x) |||
      union (ls x) fun p => image (ut p.2) (s p.1)

theorem expandRows_spec (ϕ : ConstraintSystem n k) (s : Rows k) :
    relation (expandRows (lowerSources ϕ) (upperTargets ϕ) s) = Closure.expand ϕ (relation s) := by
  ext ⟨x, y⟩
  simp only [mem_relation, expandRows, table_eq, BitVec.getElem_or, Bool.or_eq_true,
    bit_singleton, bit_image, bit_union, Closure.mem_expand, mem_relation]
  have hr : (∃ p ∈ lowerSources ϕ x, ∃ v : Var k,
      (s p.1)[v.val] = true ∧ (upperTargets ϕ p.2 v)[y.val] = true) ↔
      ∃ a, ∃ u v : Var k, ∃ b i, Lit.fLe a u ∈ ϕ ∧ (s u)[v.val] = true ∧
        Lit.leF v b ∈ ϕ ∧ a i = x ∧ b i = y := by
    constructor
    · rintro ⟨⟨u, i⟩, hp, v, hsv, hty⟩
      obtain ⟨a, hl, hx⟩ := (mem_lowerSources ϕ x u i).mp hp
      obtain ⟨b, hu, hy⟩ := (bit_upperTargets ϕ i v y).mp hty
      exact ⟨a, u, v, b, i, hl, hsv, hu, hx, hy⟩
    · rintro ⟨a, u, v, b, i, hl, hsv, hu, hx, hy⟩
      exact ⟨(u, i), (mem_lowerSources ϕ x u i).mpr ⟨a, hl, hx⟩, v, hsv,
        (bit_upperTargets ϕ i v y).mpr ⟨b, hu, hy⟩⟩
  rw [hr]
  simp only [or_assoc]

theorem relation_injective : Function.Injective (relation (k := k)) := by
  intro s t h
  apply Table.ext_fun
  funext x
  apply BitVec.eq_of_getElem_eq
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simpa only [mem_relation] using Finset.ext_iff.mp h (x, ⟨i, hi⟩)

/-- Saturation stops when no membership bit changes. -/
def closeRowsWith (ϕ : ConstraintSystem n k)
    (ls : Table k (List (Var k × Fin n))) (ut : Table n (Rows k))
    (hls : ls = lowerSources ϕ) (hut : ut = upperTargets ϕ) (s : Rows k) : Rows k :=
  let t := expandRows ls ut s
  if _h : t = s then s else closeRowsWith ϕ ls ut hls hut t
termination_by k * k - (relation s).card
decreasing_by
  simp only [t, hls, hut] at *
  have hne : relation (expandRows (lowerSources ϕ) (upperTargets ϕ) s) ≠ relation s :=
    fun he => _h (relation_injective he)
  rw [expandRows_spec] at *
  have hlt : (relation s).card < (Closure.expand ϕ (relation s)).card :=
    Finset.card_lt_card (lt_of_le_of_ne
    (Finset.subset_union_left : relation s ⊆ Closure.expand ϕ (relation s)) hne.symm)
  have hle := Finset.card_le_univ (s := Closure.expand ϕ (relation s))
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  change k * k - (Closure.expand ϕ (relation s)).card < k * k - (relation s).card
  omega

theorem closeRowsWith_spec (ϕ : ConstraintSystem n k)
    (ls : Table k (List (Var k × Fin n))) (ut : Table n (Rows k))
    (hls : ls = lowerSources ϕ) (hut : ut = upperTargets ϕ) (s : Rows k) :
    relation (closeRowsWith ϕ ls ut hls hut s) = Saturation.saturate (Closure.expand ϕ) (relation s) := by
  fun_induction closeRowsWith ϕ ls ut hls hut s with
  | case1 s t he =>
    simp only [t, hls, hut] at he
    have hfix := congrArg relation he
    rw [expandRows_spec] at hfix
    conv_rhs => rw [Saturation.saturate]
    rw [ite_eq_left (show Closure.expand ϕ (relation s) ⊆ relation s by rw [hfix])]
  | case2 s t he ih =>
    simp only [t, hls, hut, expandRows_spec] at ih he ⊢
    rw [ih]
    conv_rhs => rw [Saturation.saturate]
    split
    · rename_i hsub
      have heq := Finset.Subset.antisymm hsub Finset.subset_union_left
      exact (he (relation_injective ((expandRows_spec ϕ s).trans heq))).elim
    · congr 1
      exact (Finset.union_eq_right.mpr
        (Finset.subset_union_left : relation s ⊆ Closure.expand ϕ (relation s))).symm

/-- Reuse the pre-bucketed decomposition tables throughout saturation. -/
def closeRows (ϕ : ConstraintSystem n k) (s : Rows k) : Rows k :=
  closeRowsWith ϕ (lowerSources ϕ) (upperTargets ϕ) rfl rfl s

theorem closeRows_spec (ϕ : ConstraintSystem n k) (s : Rows k) :
    relation (closeRows ϕ s) = Saturation.saturate (Closure.expand ϕ) (relation s) :=
  closeRowsWith_spec ϕ _ _ rfl rfl s

/-- Materialize constructor arguments before saturation. -/
def cacheLiteral : Lit n k → Lit n k
  | .leF x a => .leF x (table a)
  | .fLe a x => .fLe (table a) x
  | .eqBot x => .eqBot x
  | .eqTop x => .eqTop x

@[simp] theorem cacheLiteral_eq (l : Lit n k) : cacheLiteral l = l := by
  cases l <;> simp [cacheLiteral]

@[simp] theorem map_cacheLiteral (ϕ : ConstraintSystem n k) : ϕ.map cacheLiteral = ϕ := by
  simp [show (cacheLiteral : Lit n k → Lit n k) = id from funext cacheLiteral_eq]

/-- Compute the reflexive-transitive-decomposition closure with packed rows. -/
def derivedRows (ϕ : ConstraintSystem n k) : Rows k :=
  closeRows (ϕ.map cacheLiteral) (table fun _ => 0#k)

theorem derivedRows_spec (ϕ : ConstraintSystem n k) : relation (derivedRows ϕ) = derivedPairs ϕ := by
  rw [derivedRows, closeRows_spec, map_cacheLiteral]
  congr 1
  ext p
  simp [relation]

@[simp] theorem bit_derivedRows (ϕ : ConstraintSystem n k) (x y : Var k) :
    (derivedRows ϕ x)[y.val] = true ↔ Derives ϕ x y := by
  rw [← mem_relation, derivedRows_spec, mem_derivedPairs]

end DeciNSSE.Checker
