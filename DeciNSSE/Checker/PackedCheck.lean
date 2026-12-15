import DeciNSSE.Certificates

/-! # Executable checks for path and cover certificates

The refutation checker computes every cut in a single scan. It tests the
two masks for conflict before comparing any suffixes. The cover checker
uses exactly the same packed rows and transitions as the search.
-/

namespace DeciNSSE.Checker

open BitSet Certificates UpperBound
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

/-- Record the starting cut and the result of each one-letter image once. -/
def PathIndex.cuts (p : PathIndex n k) (w : Word n) : Vector (Cut k) (w.length + 1) :=
  ⟨(w.scanl p.step p.start).toArray, by simp⟩

@[simp] theorem PathIndex.get_cuts (p : PathIndex n k) (w : Word n) (i : ℕ)
    (hi : i < w.length + 1) : (p.cuts w)[i] = p.eval (w.take i) := by
  simp [cuts, List.getElem_scanl, eval]

/-- Test the final cut, forced bottoms, and every conflicting pair, including equal cuts. -/
def checkPathPacked (p : PathIndex n k) (w : Word n) : Bool :=
  let cuts := p.cuts w
  !p.hasChild cuts[w.length] &&
    decide (∀ i : Fin (w.length + 1), meets cuts[i.val].targets p.bottom = false ∧
      ∀ j : Fin (w.length + 1), conflict cuts[i.val] cuts[j.val] = true →
        ¬ (w.drop j.val <+: w.drop i.val))

theorem checkPathPacked_iff (p : PathIndex n k) (w : Word n) :
    checkPathPacked p w = true ↔ p.Passes w := by
  simp only [checkPathPacked, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    PathIndex.get_cuts, List.take_length]
  constructor
  · rintro ⟨last, all⟩
    refine ⟨fun i hi => (all ⟨i, by omega⟩).1, last, ?_⟩
    intro i hi j hj hp
    exact Bool.eq_false_iff.mpr fun hc => (all ⟨i, by omega⟩).2 ⟨j, by omega⟩ hc hp
  · rintro ⟨clear, last, compare⟩
    refine ⟨last, fun i => ⟨clear i (by omega), ?_⟩⟩
    intro j hc hp
    exact Bool.noConfusion (hc.symm.trans (compare i (by omega) j (by omega) hp))

/-- Packed refutation check used by both executables. -/
def checkRefutationPacked (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (cert : Refutation n) : Bool :=
  packedSatB c ϕ && checkPathPacked (sidePath c ϕ x y cert.side) cert.word

theorem checkRefutationPacked_eq_refutesB (c : Fin n → Bool) (ϕ : ConstraintSystem n k)
    (x y : Var k) (cert : Refutation n) :
    checkRefutationPacked c ϕ x y cert = refutesB c ϕ x y cert.side cert.word := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkRefutationPacked, refutesB, Bool.and_eq_true, checkPathPacked_iff,
    sidePath_iff, packedSatB_eq]

/-- The cover test already works directly on the two signed bit masks. -/
def checkEntailmentPacked (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) :
    Entailment n → Bool
  | .unsat => !(packedSatB c ϕ)
  | .cover l r => checkEntailment c ϕ x y (.cover l r)

theorem checkEntailmentPacked_sound (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (cert : Entailment n) (h : checkEntailmentPacked c ϕ x y cert = true) :
    Entails c ϕ x y := by
  apply checkEntailment_sound c ϕ x y cert
  cases cert with
  | unsat => simpa only [checkEntailmentPacked, packedSatB_eq, checkEntailment] using h
  | cover => exact h

end DeciNSSE.Checker
