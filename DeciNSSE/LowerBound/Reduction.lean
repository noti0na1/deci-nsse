import DeciNSSE.LowerBound.Emitter.Holes
import DeciNSSE.LowerBound.Reader.TilingReader
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Reduction of exponential tiling to non-entailment

The source is the tiling of an open square of side `2 ^ p` with a succinct boundary
(`Square.Valid`). Tobies, Corollary 5.14, gives a fixed domino system for which tiling
the torus of side `2 ^ (w.length + 1)` with initial word `w` is NEXPTIME-hard.
`LowerBound.unwrapTorus_iff` reduces this torus problem to the open square.

A tiling gives non-entailment over arbitrary, regular and finite trees in the signature
with bottom and top. Lean proves reduction correctness and bounds its output size
in `torusSystem_size`. The torus hardness theorem is cited, and the polynomial running
time of the reduction is not formalized.

## Main declarations

- `emit_correct` characterizes the query emitted from a covariant stopping table.
- `varianceLift`, `varianceLift_holes` use doubled letters before the variance lift.
- `tilingSystem`, `tilingSystem_correct`, `tilingSystem_size` give the
  reduction and its polynomial bounds.
- `torusSystem_correct`, `torusSystem_size`, `initialWordSystem_correct`,
  `initialWordSystem_size` compose the reduction with `unwrapTorus`.
-/

namespace DeciNSSE.LowerBound

open UpperBound

variable {n t : ℕ} {D : Type*}

private theorem entails_of_holes {k : ℕ} {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {x y : Var k}
    {P : Prop} (hf : SatisfiableFin c ϕ)
    (hl : (∃ w, sideB c ϕ x y .left w = true) ↔ P) (hr : ∀ w, ¬ sideB c ϕ x y .right w = true) :
    (Entails c ϕ x y ↔ ¬ P) ∧ (EntailsReg c ϕ x y ↔ ¬ P) ∧ (EntailsFin c ϕ x y ↔ ¬ P) := by
  have hs : Satisfiable c ϕ := let ⟨σ, hσ⟩ := hf; ⟨FiniteTree.toTree ∘ σ, hσ⟩
  have he : Entails c ϕ x y ↔ ¬ P := by
    rw [← hl, entails_iff_not_sideUnsafe, not_exists]
    simp only [← sideB_iff hs]
    exact ⟨fun h => h .left, fun h θ => by cases θ <;> [exact h; exact hr]⟩
  exact ⟨he, (entailsReg_iff_entails ..).trans he,
    (entailsFin_iff c ϕ x y).trans
      ⟨fun h => h.elim (fun hn => (hn hf).elim) he.mp, fun h => Or.inr (he.mpr h)⟩⟩

/-- At every positive arity the covariant emitted system has a finite solution, its left holes
are exactly the table holes, and its right side has no hole. Entailment in each tree domain is
equivalent to absence of a table hole. -/
theorem emit_correct (hn : 0 < n) (M : StoppingTable (Fin n)) :
    let Z := emit M
    let c : Fin n → Bool := fun _ => false
    SatisfiableFin c Z.system ∧
    (∀ w, sideB c Z.system Z.x Z.y .left w = true ↔ M.Hole w) ∧
    (∀ w, ¬ sideB c Z.system Z.x Z.y .right w = true) ∧
    (Entails c Z.system Z.x Z.y ↔ ¬ ∃ w, M.Hole w) ∧
    (EntailsReg c Z.system Z.x Z.y ↔ ¬ ∃ w, M.Hole w) ∧
    (EntailsFin c Z.system Z.x Z.y ↔ ¬ ∃ w, M.Hole w) := by
  let c : Fin n → Bool := fun _ => false
  let Z := emit M
  have sat := (Emitter.polarized M).finite c
  have sep := (Emitter.separated M).signed c
  have left (w) : sideB c Z.system Z.x Z.y .left w = true ↔ M.Hole w := by
    rw [sideB_iff_no_event]
    apply (Emitter.left_hole M hn (singleTrack _ false) sep w).trans
    simp only [StoppingTable.Hole,
      IsComparison, singleTrack, forall_true_left, and_imp]
  have right (w) : ¬ sideB c Z.system Z.x Z.y .right w = true :=
    fun h => (sideB_iff_no_event.mp h) (Emitter.right_clear M hn (singleTrack _ true) sep w)
  exact ⟨sat, left, right, entails_of_holes sat (exists_congr left) right⟩

/-- Encode a binary word by repeating each bit twice in the first two constructor directions. -/
abbrev doubleWord (hn : 2 ≤ n) (u : List (Fin 2)) : List (Fin n) :=
  (doubledCode hn).encode u

/-- Compile a binary table to read doubled directions, remembering the first bit until its
matching direction is read. -/
abbrev doubleTable (hn : 2 ≤ n) (M : StoppingTable (Fin 2)) : StoppingTable (Fin n) :=
  (doubledCode hn).decodeTable M

/-- Pairing each state with the three doubled-letter phases requires at most `3 * M.size + 1`
states including the sink. -/
theorem doubleTable_size (hn : 2 ≤ n) (M : StoppingTable (Fin 2)) :
    (doubleTable hn M).size ≤ 3 * M.size + 1 := by
  rw [FixedCode.decodeTable_size]
  change M.size * 3 + 1 ≤ _
  omega

/-- The doubled table's holes are exactly the doubled encodings of binary table holes. -/
theorem doubleTable_hole_iff (hn : 2 ≤ n) (M : StoppingTable (Fin 2)) (w) :
    (doubleTable hn M).Hole w ↔ ∃ u, M.Hole u ∧ w = doubleWord hn u :=
  (doubledCode hn).hole_iff M w

/-- Emit the doubled-letter table and take two signed copies of its variables to implement the
specified variance. -/
def varianceLift (hn : 2 ≤ n) (c : Fin n → Bool) (M : StoppingTable (Fin 2)) : Query n :=
  let Z := emit (doubleTable hn M)
  ⟨2 * Z.vars, signed c Z.system, sv Z.x false, sv Z.y false⟩

/-- The variance lift has a finite solution, its left holes are the doubled binary holes, and
its right side has no holes. -/
theorem varianceLift_holes (hn : 2 ≤ n) (c : Fin n → Bool) (M : StoppingTable (Fin 2)) :
    let Z := varianceLift hn c M
    SatisfiableFin c Z.system ∧
    (∀ w, sideB c Z.system Z.x Z.y .left w = true ↔ ∃ u, M.Hole u ∧ w = doubleWord hn u) ∧
    ∀ w, ¬ sideB c Z.system Z.x Z.y .right w = true := by
  let B := doubleTable hn M
  have sep := ((Emitter.separated B).signed c).signed c
  have zero (u : List (Fin 2)) : polarity c (doubleWord hn u) = false := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      change (c (Fin.castLE hn a) ^^
        (c (Fin.castLE hn a) ^^ polarity c (doubleWord hn u))) = false
      rw [ih]; cases c (Fin.castLE hn a) <;> rfl
  have even (a b : List (Fin n)) (h : (B.dfa.eval a, B.dfa.eval b) ∈ B.pairs) :
      polarity c a = polarity c b := by
    obtain ⟨u, v, hu, hv⟩ := (doubledCode hn).pair_boundaries M a b h
    rw [hu, hv, zero, zero]
  refine ⟨((Emitter.polarized B).signed c).finite c, ?_,
    fun w h => (sideB_iff_no_event.mp h)
      (Emitter.right_clear B (by omega) (varianceTrack _ c true) sep w)⟩
  intro w
  rw [sideB_iff_no_event]
  apply (Emitter.left_hole B (by omega) (varianceTrack _ c false) sep w).trans
  apply Iff.trans _ (doubleTable_hole_iff hn M w)
  rw [StoppingTable.Hole]
  apply and_congr_right
  intro _
  constructor
  · exact fun h s e hs he hp hr => h s e ⟨hs, he, hp⟩ (even _ _ hr) hr
  · exact fun h s e hc _ => h s e hc.1 hc.2.1 hc.2.2

/-- Compile a boundary-constrained square into a flat system and query at the given arity and
variance. -/
def tilingSystem [DecidableEq D] (hn : 2 ≤ n) (c : Fin n → Bool)
    (I : Square D) (e : D ≃ Fin t) : Query n :=
  varianceLift hn c (tilingReader I e)

/-- The emitted system has a finite solution and entails its query over arbitrary, regular and
finite trees exactly when the square has no valid tiling. -/
theorem tilingSystem_correct [DecidableEq D] (hn : 2 ≤ n) (c : Fin n → Bool) (I : Square D)
    (e : D ≃ Fin t) :
    let Z := tilingSystem hn c I e
    SatisfiableFin c Z.system ∧
    (Entails c Z.system Z.x Z.y ↔ ¬ ∃ g, I.Valid g) ∧
    (EntailsReg c Z.system Z.x Z.y ↔ ¬ ∃ g, I.Valid g) ∧
    (EntailsFin c Z.system Z.x Z.y ↔ ¬ ∃ g, I.Valid g) := by
  let Z := tilingSystem hn c I e
  obtain ⟨hf, hl, hr⟩ := varianceLift_holes hn c (tilingReader I e)
  have left : (∃ w, sideB c Z.system Z.x Z.y .left w = true) ↔ ∃ g, I.Valid g := by
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨u, hu, _⟩ := (hl w).mp hw
      obtain ⟨g, hg, _⟩ := (tilingReader_hole_iff I e u).mp hu
      exact ⟨g, hg⟩
    · rintro ⟨g, hg⟩
      have hb := (tilingReader_hole_iff I e _).mpr ⟨g, hg, rfl⟩
      exact ⟨_, (hl _).mpr ⟨_, hb, rfl⟩⟩
  exact ⟨hf, entails_of_holes hf left hr⟩

/-- For the binary state allowance `m`, the emitted system uses at most `18 * m + 8` variables and
`128 * (n + 1) * (m + 1) ^ 2` literals. -/
theorem tilingSystem_size [DecidableEq D] (hn : 2 ≤ n) (c : Fin n → Bool) (I : Square D)
    (e : D ≃ Fin t) :
    let Z := tilingSystem hn c I e
    let m := stateBound I.p t I.initial.length
    Z.vars ≤ 18 * m + 8 ∧ Z.system.length ≤ 128 * (n + 1) * (m + 1) ^ 2 := by
  let m := stateBound I.p t I.initial.length
  let B := doubleTable hn (tilingReader I e)
  have hb : B.size ≤ 3 * m + 1 := (doubleTable_size ..).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (tilingReader_size I e)) 1)
  obtain ⟨hv, hl⟩ := emit_size B
  change 2 * (emit B).vars ≤ _ ∧ (signed c (emit B).system).length ≤ _
  refine ⟨by rw [hv]; omega, ?_⟩
  apply (Words.length_flatMap_le _ (signedLit c) (c := 2) (fun a _ => by cases a <;> rfl)).trans
  calc
    _ ≤ ((3 * m + 1) * (1 + n * (3 * m + 1 + 3)) + 1) * 2 := by
      gcongr; exact hl.trans (by gcongr)
    _ ≤ 128 * (n + 1) * (m + 1) ^ 2 := by ring_nf; omega

/-- Product equivalence numbering triples of tiles in `Fin (t * (t * t))`. -/
def tripleNumber (e : D ≃ Fin t) : (D × D × D) ≃ Fin (t * (t * t)) :=
  (e.prodCongr ((e.prodCongr e).trans finProdFinEquiv)).trans finProdFinEquiv

/-- Apply the triple-tile unwrapping at unary exponent `p` and compile the resulting square to an
entailment query. Correctness requires the initial word to fit the side, `w.length ≤ 2 ^ p`. -/
def torusSystem [Fintype D] [DecidableEq D] (hn : 2 ≤ n) (c : Fin n → Bool) (A : Domino D)
    (p : ℕ) (w : List D) (e : D ≃ Fin t) : Query n :=
  tilingSystem hn c (unwrapTorus A p w) (tripleNumber e)

/-- When the initial word fits on row zero (`w.length ≤ 2 ^ p`), the emitted torus system has a
finite solution and entails its query in each tree domain exactly when no torus tiling extends
`w`. -/
theorem torusSystem_correct [Fintype D] [DecidableEq D] (hn : 2 ≤ n) (c : Fin n → Bool)
    (A : Domino D) (p : ℕ) (w : List D) (hw : w.length ≤ 2 ^ p) (e : D ≃ Fin t) :
    let Z := torusSystem hn c A p w e
    let solution := ∃ g, IsTorusTiling A (2 ^ p) (2 ^ p) w g
    SatisfiableFin c Z.system ∧ (Entails c Z.system Z.x Z.y ↔ ¬ solution) ∧
      (EntailsReg c Z.system Z.x Z.y ↔ ¬ solution) ∧
      (EntailsFin c Z.system Z.x Z.y ↔ ¬ solution) := by
  dsimp only
  rw [unwrapTorus_iff A p w hw]
  exact tilingSystem_correct hn c (unwrapTorus A p w) (tripleNumber e)

/-- The variable and literal bounds for a torus use the cubic tile alphabet of `unwrapTorus` and
the length of the initial word. -/
theorem torusSystem_size [Fintype D] [DecidableEq D] (hn : 2 ≤ n) (c : Fin n → Bool)
    (A : Domino D) (p : ℕ) (w : List D) (e : D ≃ Fin t) :
    let Z := torusSystem hn c A p w e
    let m := stateBound p (t * (t * t)) w.length
    Z.vars ≤ 18 * m + 8 ∧ Z.system.length ≤ 128 * (n + 1) * (m + 1) ^ 2 := by
  simpa only [torusSystem, unwrapTorus, List.length_map] using
    tilingSystem_size hn c (unwrapTorus A p w) (tripleNumber e)

/-- At side `2 ^ (w.length + 1)` the emitted system has a finite solution and entails its query
in each domain exactly when the torus has no tiling with initial word `w`. -/
theorem initialWordSystem_correct [Fintype D] [DecidableEq D] (hn : 2 ≤ n) (c : Fin n → Bool)
    (A : Domino D) (w : List D) (e : D ≃ Fin t) :
    let p := w.length + 1
    let Z := torusSystem hn c A p w e
    let solution := ∃ g, IsTorusTiling A (2 ^ p) (2 ^ p) w g
    SatisfiableFin c Z.system ∧ (Entails c Z.system Z.x Z.y ↔ ¬ solution) ∧
      (EntailsReg c Z.system Z.x Z.y ↔ ¬ solution) ∧
      (EntailsFin c Z.system Z.x Z.y ↔ ¬ solution) :=
  torusSystem_correct hn c A _ w (Nat.le_of_lt ((Nat.lt_succ_self _).trans Nat.lt_two_pow_self)) e

/-- The polynomial output bounds apply to the initial-word family with exponent `w.length + 1`
and the cubic tile alphabet. -/
theorem initialWordSystem_size [Fintype D] [DecidableEq D] (hn : 2 ≤ n) (c : Fin n → Bool)
    (A : Domino D) (w : List D) (e : D ≃ Fin t) :
    let p := w.length + 1
    let Z := torusSystem hn c A p w e
    let m := stateBound p (t * (t * t)) w.length
    Z.vars ≤ 18 * m + 8 ∧ Z.system.length ≤ 128 * (n + 1) * (m + 1) ^ 2 :=
  torusSystem_size hn c A _ w e

end DeciNSSE.LowerBound
