import DeciNSSE.Certificates
import DeciNSSE.Checker.Reader

/-! # Checking certificates with packed readers

The executable checkers run the packed side readers of `Checker.Reader` and the
packed closure of `Checker.Closure`. They are the checkers used by `solve` and by
the `nsse-check` CLI command.

- `packedSatB` precomputes four bit masks over the packed closure (`O(|ψ| + k)`).
- `checkHole` scans prefix states in one `O(|w|)` pass and checks `O(1)` bitwise
  `admitted` before testing suffix prefixes.

## Main declarations

- `Checker.packedSatB`, `Checker.packedSatB_eq`: packed satisfiability, equal to `satB`.
- `Checker.checkHole`, `Checker.checkHole_iff`: linear-scan packed hole check.
- `Checker.checkRefutationPacked`, `Checker.checkRefutationPacked_eq_refutesB`:
  packed refutation check, equal to `refutesB`.
- `Checker.checkCoverPacked`, `Checker.checkSidePacked`,
  `Checker.checkEntailmentPacked`, `Checker.checkEntailmentPacked_sound`:
  packed cover and entailment checks.
-/

namespace DeciNSSE.Checker

open BitSet Certificates LabelReader
open scoped List

variable {n k : ℕ}

/-- Satisfiability with four precomputed bit masks over the packed closure. -/
def packedSatB (c : Fin n → Bool) (ϕ : ConstraintSystem n k) : Bool :=
  let ψ := signed c ϕ
  let d := derivedRows ψ
  let lowerFMask := union (lowerLits ψ) fun p => d p.2
  let lowerTopMask := union (topVars ψ) d
  let upperFMask := ofList ((upperLits ψ).map Prod.fst)
  let upperBotMask := ofList (botVars ψ)
  !((List.finRange (2 * k)).any fun x =>
    let lt := lowerTopMask[x.val]
    let lf := lowerFMask[x.val]
    let ub := meets (d x) upperBotMask
    let uf := meets (d x) upperFMask
    (lt && ub) || (lt && uf) || (lf && ub))

/-- Packed satisfiability agrees with the specification `satB`. -/
theorem packedSatB_eq (c : Fin n → Bool) (ϕ : ConstraintSystem n k) :
    packedSatB c ϕ = satB c ϕ := by
  have hlf (x : Var (2 * k)) :
      (union (lowerLits (signed c ϕ)) fun p => derivedRows (signed c ϕ) p.2)[x.val] = true ↔
        ∃ p ∈ lowerLits (signed c ϕ), Derives (signed c ϕ) p.2 x := by
    simp [bit_union, bit_derivedRows]
  have hlt (x : Var (2 * k)) :
      (union (topVars (signed c ϕ)) (derivedRows (signed c ϕ)))[x.val] = true ↔
        ∃ u ∈ topVars (signed c ϕ), Derives (signed c ϕ) u x := by
    simp [bit_union, bit_derivedRows]
  have huf (x : Var (2 * k)) :
      meets (derivedRows (signed c ϕ) x)
        (ofList ((upperLits (signed c ϕ)).map Prod.fst)) = true ↔
        ∃ p ∈ upperLits (signed c ϕ), Derives (signed c ϕ) x p.1 := by
    simp only [meets_iff, bit_derivedRows, bit_ofList, List.mem_map]
    exact ⟨fun ⟨_, hdx, p, hp, hpe⟩ => ⟨p, hp, hpe ▸ hdx⟩,
      fun ⟨p, hp, hdx⟩ => ⟨p.1, hdx, p, hp, rfl⟩⟩
  have hub (x : Var (2 * k)) :
      meets (derivedRows (signed c ϕ) x) (ofList (botVars (signed c ϕ))) = true ↔
        ∃ v ∈ botVars (signed c ϕ), Derives (signed c ϕ) x v := by
    simp [meets_iff, bit_derivedRows, bit_ofList, and_comm]
  apply Bool.eq_iff_iff.mpr
  simp only [packedSatB, satB, labelClashB, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, mem_derivedPairs, hlf, hlt, huf, hub, or_assoc]

/-- Tail-recursive `O(|w|)` scan of prefix DFA states into a preallocated `Array`. -/
private def scanStatesGo {α Q : Type} (step : Q → α → Q) :
    (w : List α) → Q → Array Q → Array Q
  | [], q, acc => acc.push q
  | a :: w, q, acc => scanStatesGo step w (step q a) (acc.push q)

private theorem size_scanStatesGo {α Q : Type} (step : Q → α → Q) :
    ∀ (w : List α) (q : Q) (acc : Array Q),
      (scanStatesGo step w q acc).size = acc.size + w.length + 1
  | [], q, acc => by simp [scanStatesGo]
  | a :: w, q, acc => by
    simp only [scanStatesGo, size_scanStatesGo, Array.size_push, List.length_cons]
    omega

private theorem getElem_scanStatesGo {α Q : Type} (M : DFA α Q) :
    ∀ (w : List α) (q : Q) (acc : Array Q) (i : ℕ) (hi : i < (scanStatesGo M.step w q acc).size),
      (scanStatesGo M.step w q acc)[i] =
        if h : i < acc.size then acc[i] else M.evalFrom q (w.take (i - acc.size))
  | [], q, acc, i, hi => by
    simp only [scanStatesGo, Array.getElem_push]
    split_ifs with h
    · rfl
    · simp
  | a :: w, q, acc, i, hi => by
    simp only [scanStatesGo] at hi ⊢
    rw [getElem_scanStatesGo M w (M.step q a) (acc.push q) i hi]
    simp only [Array.size_push]
    by_cases h1 : i < acc.size
    · have h2 : i < acc.size + 1 := by omega
      simp [h1, h2, Array.getElem_push]
    · by_cases h2 : i = acc.size
      · subst h2
        simp [Array.getElem_push]
      · have h3 : ¬ i < acc.size + 1 := by omega
        have hsub : i - acc.size = (i - (acc.size + 1)) + 1 := by omega
        simp only [h1, h3, dite_false, hsub, List.take_succ_cons, DFA.evalFrom_cons]

/-- Compute all prefix DFA states `evalFrom q (w.take i)` in one `O(|w|)` pass. -/
private def scanStates {α Q : Type} (step : Q → α → Q) (w : List α) (q : Q) :
    Vector Q (w.length + 1) :=
  ⟨scanStatesGo step w q (Array.emptyWithCapacity (w.length + 1)),
    by simp [size_scanStatesGo]⟩

private theorem getElem_scanStates {α Q : Type} (M : DFA α Q) (w : List α) (q : Q)
    (i : ℕ) (hi : i < w.length + 1) :
    (scanStates M.step w q)[i] = M.evalFrom q (w.take i) := by
  change (scanStatesGo M.step w q _)[i]'(by simp [size_scanStatesGo]; exact hi) = _
  rw [getElem_scanStatesGo]
  simp

/-- Scan prefix states in `O(|w|)` and test `O(1)` `admitted` before prefix comparison. -/
def checkHole (r : PackedReader n (2 * k)) (w : List (Fin n)) : Bool :=
  let qs := scanStates r.step w r.start
  decide (r.accept qs[w.length] = false ∧
    ∀ s e : Fin (w.length + 1), s.val < e.val →
      admitted qs[s.val] qs[e.val] = true → ¬ (w.drop e.val <+: w.drop s.val))

/-- The packed hole check accepts exactly the holes of the packed reader. -/
theorem checkHole_iff (r : PackedReader n (2 * k)) (w : List (Fin n)) :
    checkHole r w = true ↔ r.toReader.IsHole w := by
  have hq (i : ℕ) (hi : i < w.length + 1) :
      (scanStates r.step w r.start)[i] = r.machine.eval (w.take i) :=
    getElem_scanStates r.machine w r.start i hi
  simp only [checkHole, decide_eq_true_eq, hq, List.take_length, Reader.isHole_iff,
    PackedReader.toReader, Set.mem_ofPred_eq, Bool.eq_false_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h s e hse he hp ha
    exact h ⟨s, by omega⟩ ⟨e, by omega⟩ hse ha hp
  · intro h s e hse ha hp
    exact h s e hse (by have := e.isLt; omega) hp ha

/-- The packed implementation of the refutation checker. -/
def checkRefutationPacked (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (cert : Refutation n) : Bool :=
  packedSatB c ϕ && checkHole (packedSideReader c ϕ x y cert.side) cert.word

/-- The packed refutation checker computes `refutesB`, hence also
`Certificates.checkRefutation`. -/
theorem checkRefutationPacked_eq_refutesB (c : Fin n → Bool) (ϕ : ConstraintSystem n k)
    (x y : Var k) (cert : Refutation n) :
    checkRefutationPacked c ϕ x y cert = refutesB c ϕ x y cert.side cert.word := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkRefutationPacked, refutesB, Bool.and_eq_true, decide_eq_true_eq,
    checkHole_iff, packedSideReader_hole, packedSatB_eq]

/-- Check a covering automaton over the states of a packed reader. -/
def checkCoverPacked (r : PackedReader n (2 * k)) (cert : Cover (Fin n)) : Bool :=
  checkCover r.toReader cert

/-- Check the covering automaton of one side over its packed reader. -/
def checkSidePacked (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (θ : Side) (cert : Cover (Fin n)) : Bool :=
  checkCoverPacked (packedSideReader c ϕ x y θ) cert

/-- An accepted packed cover excludes every hole of its side. -/
theorem checkSidePacked_sound (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (θ : Side) (cert : Cover (Fin n)) (h : checkSidePacked c ϕ x y θ cert = true) :
    ∀ w, ¬ SideHole c ϕ x y θ w := by
  intro w hw
  exact checkCover_sound _ cert h w ((packedSideReader_hole c ϕ x y θ w).mpr hw)

/-- Entailment uses unsatisfiability or two accepted covers. The two side readers share
one closure and one set of transition matrices. -/
def checkEntailmentPacked (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) :
    Entailment n → Bool
  | .unsat => !(packedSatB c ϕ)
  | .cover l r =>
    let readers := packedSideReaders c ϕ x y
    checkCoverPacked readers.1 l && checkCoverPacked readers.2 r

/-- An accepted packed entailment certificate proves arbitrary-tree entailment. -/
theorem checkEntailmentPacked_sound (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (cert : Entailment n) (h : checkEntailmentPacked c ϕ x y cert = true) :
    Entails c ϕ x y := by
  cases cert with
  | unsat =>
    apply Certificates.checkEntailment_sound c ϕ x y .unsat
    simpa only [checkEntailmentPacked, packedSatB_eq, Certificates.checkEntailment] using h
  | cover l r =>
    simp only [checkEntailmentPacked, packedSideReaders_eq, Bool.and_eq_true] at h
    obtain ⟨hl, hr⟩ := h
    apply entails_iff_sideHoles.mpr
    exact Or.inr ⟨fun ⟨w, hw⟩ => checkSidePacked_sound c ϕ x y .left l hl w hw,
      fun ⟨w, hw⟩ => checkSidePacked_sound c ϕ x y .right r hr w hw⟩

end DeciNSSE.Checker
