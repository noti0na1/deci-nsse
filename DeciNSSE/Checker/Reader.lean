import DeciNSSE.Checker.Closure
import DeciNSSE.Reader.Bridge

/-! # Packed label readers

The packed reader is the executable counterpart of `LabelReader.toReader`:
its states store the two label sets as bit masks, its transitions use shared
pre-bucketed transition matrices, and `admitted` flips sign blocks in `O(1)`
via `BitVec.rotateLeft k`.

## Main declarations

- `Checker.PackedState`, `Checker.PackedState.decode`: packed label states and
  decoding into `LabelReader.State`.
- `Checker.PackedReader`, `Checker.packedReader`, `Checker.packedSideReader`,
  `Checker.packedSideReaders`: packed readers sharing closure and transpose rows.
- `Checker.admitted`, `Checker.admitted_spec`: `O(1)` bitwise admission test.
- `Checker.packedReader_hole`, `Checker.packedSideReader_hole`: exact hole-language
  equivalence with `LabelReader`.
-/

namespace DeciNSSE.Checker

open BitSet LabelReader

variable {n m k : ℕ}

/-- A packed label state: upper labels, lower labels, and the readiness latch. -/
structure PackedState (m : ℕ) where
  /-- The upper labels, as a bit mask. -/
  upper : BitVec m
  /-- The lower labels, as a bit mask. -/
  lower : BitVec m
  /-- Whether readiness occurred at a strictly earlier cut. -/
  latched : Bool
  deriving DecidableEq, BEq, Hashable, Ord, Inhabited

/-- Decode a packed state into a state of the finite-set reader `LabelReader.reader`. -/
def PackedState.decode (s : PackedState m) : LabelReader.State m :=
  ⟨BitSet.decode s.upper, BitSet.decode s.lower, s.latched⟩

/-- The transpose closure rows. -/
def inverseRows (d : Rows m) : Rows m :=
  table fun y => Fin.foldl m (fun acc x => if (d x)[y.val] then acc ||| singleton x else acc) 0#m

/-- A transposed row holds exactly the sources of a column. -/
@[simp] theorem bit_inverseRows (d : Rows m) (x y : Fin m) :
    (inverseRows d y)[x.val] = true ↔ (d x)[y.val] = true := by
  simp [inverseRows, bit_finFoldl_or]

/-- One-letter upper paths, with closure and pre-bucketed upper steps shared across rows. -/
def upperRows (ψ : ConstraintSystem n m) (d : Rows m) : Table n (Rows m) :=
  table fun i =>
    let step := scatterOr ((upperLits ψ).map fun p => (p.1, d (p.2 i)))
    table fun x => image step (d x)

/-- One-letter lower paths, with transposed closure `di` and pre-bucketed lower steps shared. -/
def lowerRows (ψ : ConstraintSystem n m) (di : Rows m) : Table n (Rows m) :=
  table fun i =>
    let step := scatterOr ((lowerLits ψ).map fun p => (p.2, di (p.1 i)))
    table fun y => image step (di y)

/-- The upper rows of a letter are the one-letter upper path judgments. -/
theorem upperRows_spec (ψ : ConstraintSystem n m) (i : Fin n) (x y : Var m) :
    (upperRows ψ (derivedRows ψ) i x)[y.val] = true ↔
      PathDecision.upper ψ (derivedPairs ψ) [i] x y = true := by
  simp only [upperRows, table_eq, bit_image, bit_scatterOr, List.mem_map, Prod.mk.injEq,
    PathDecision.upper, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, mem_derivedPairs,
    bit_derivedRows]
  constructor
  · rintro ⟨v, hxv, _, ⟨p, hp, rfl, rfl⟩, hpy⟩
    exact ⟨p, hp, hxv, (bit_derivedRows ψ (p.2 i) y).mp hpy⟩
  · rintro ⟨p, hp, hxv, hpy⟩
    exact ⟨p.1, hxv, derivedRows ψ (p.2 i), ⟨p, hp, rfl, rfl⟩, (bit_derivedRows ψ (p.2 i) y).mpr hpy⟩

/-- The lower rows of a letter are the one-letter lower path judgments. -/
theorem lowerRows_spec (ψ : ConstraintSystem n m) (i : Fin n) (x y : Var m) :
    (lowerRows ψ (inverseRows (derivedRows ψ)) i y)[x.val] = true ↔
      PathDecision.lower ψ (derivedPairs ψ) [i] x y = true := by
  simp only [lowerRows, table_eq, bit_image, bit_scatterOr, List.mem_map, Prod.mk.injEq,
    bit_inverseRows, PathDecision.lower, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    mem_derivedPairs, bit_derivedRows]
  constructor
  · rintro ⟨v, hvy, _, ⟨p, hp, rfl, rfl⟩, hpx⟩
    exact ⟨p, hp, hvy, (bit_derivedRows ψ x (p.1 i)).mp ((bit_inverseRows _ x _).mp hpx)⟩
  · rintro ⟨p, hp, hvy, hpx⟩
    exact ⟨p.2, hvy, inverseRows (derivedRows ψ) (p.1 i), ⟨p, hp, rfl, rfl⟩,
      (bit_inverseRows _ x _).mpr ((bit_derivedRows ψ x (p.1 i)).mpr hpx)⟩

/-- The three readiness intersections. -/
def ready (bot top : BitVec m) (s : PackedState m) : Bool :=
  meets s.upper bot || meets s.lower top || meets s.upper s.lower

/-- The packed readiness test is readiness of the decoded label sets. -/
theorem ready_spec (ψ : ConstraintSystem n m) (s : PackedState m) :
    ready (ofList (botVars ψ)) (ofList (topVars ψ)) s = true ↔
      LabelReader.Ready ψ s.decode.U s.decode.L := by
  simp only [ready, Bool.or_eq_true, meets_iff, bit_ofList, LabelReader.Ready,
    PackedState.decode, mem_decode]
  simp only [or_assoc]

private theorem bit_rotateLeft_flipV (v : BitVec (2 * k)) (i : Fin (2 * k)) :
    (v.rotateLeft k)[i.val] = v[(SignDuality.flipV i).val] := by
  rw [BitVec.getElem_rotateLeft]
  have hi := i.isLt
  have hmod : k % (2 * k) = k := Nat.mod_eq_of_lt (by omega)
  split_ifs with h'
  · congr 1
    have hlt : i.val < k := by omega
    unfold SignDuality.flipV sv base sign
    simp only [hlt, dite_true, ite_true, Bool.not_false, hmod]
    omega
  · congr 1
    have hge : ¬ i.val < k := by omega
    unfold SignDuality.flipV sv base sign
    simp only [hge, dite_false, ite_false, Bool.not_true, Bool.false_eq_true, hmod]

/-- `O(1)` bitwise admission test: lower-to-upper intersection or sign-swapped
upper-to-upper intersection via `rotateLeft k`. -/
def admitted (s t : PackedState (2 * k)) : Bool :=
  meets s.lower t.upper || meets (s.upper.rotateLeft k) t.upper

/-- The packed admission test is the admission of the decoded states. -/
theorem admitted_spec (s t : PackedState (2 * k)) :
    admitted s t = true ↔ LabelReader.Admitted s.decode t.decode := by
  simp only [admitted, Bool.or_eq_true, meets_iff, bit_rotateLeft_flipV,
    LabelReader.Admitted, PackedState.decode, mem_decode]
  refine or_congr_right ⟨fun ⟨i, h1, h2⟩ => ⟨SignDuality.flipV i, h1, by simpa using h2⟩,
    fun ⟨j, h1, h2⟩ => ⟨SignDuality.flipV j, by simpa using h1, h2⟩⟩

/-- A packed reader with shared transition matrices and constant-time label tests. -/
structure PackedReader (n m : ℕ) where
  /-- For each letter, the one-letter upper extension of each variable. -/
  upper : Table n (Rows m)
  /-- For each letter, the one-letter lower extension of each variable. -/
  lower : Table n (Rows m)
  /-- The variables with a bottom literal. -/
  bot : BitVec m
  /-- The variables with a top literal. -/
  top : BitVec m
  /-- The variables with an upper constructor literal. -/
  child : BitVec m
  /-- The start state. -/
  start : PackedState m

/-- The packed reader of `ψ ⊨? X ≤ Y` over shared closure rows `d` and transpose `di`. -/
def packedReaderOf (ψ : ConstraintSystem n m) (d di : Rows m) (X Y : Var m) : PackedReader n m :=
  ⟨upperRows ψ d, lowerRows ψ di, ofList (botVars ψ), ofList (topVars ψ),
    ofList ((upperLits ψ).map Prod.fst), ⟨d X, di Y, false⟩⟩

/-- The packed reader of `ψ ⊨? X ≤ Y`, the packed counterpart of `LabelReader.toReader ψ X Y`.
The closure, its transpose, and the transition matrices are computed once. -/
def packedReader (ψ : ConstraintSystem n m) (X Y : Var m) : PackedReader n m :=
  let d := derivedRows ψ
  packedReaderOf ψ d (inverseRows d) X Y

/-- One reader transition: extend both label sets and update the latch. -/
def PackedReader.step (r : PackedReader n m) (s : PackedState m) (a : Fin n) : PackedState m :=
  ⟨image (r.upper a) s.upper, image (r.lower a) s.lower,
    s.latched || ready r.bot r.top s⟩

/-- Acceptance: the latch, current readiness, or a child. -/
def PackedReader.accept (r : PackedReader n m) (s : PackedState m) : Bool :=
  s.latched || ready r.bot r.top s || meets s.upper r.child

/-- The packed reader as a DFA. Its accept set is the set of accepted states. -/
def PackedReader.machine (r : PackedReader n m) : DFA (Fin n) (PackedState m) :=
  ⟨r.step, r.start, {s | r.accept s = true}⟩

/-- Decoding the packed start state gives the start state of the finite-set reader. -/
theorem packedReader_start (ψ : ConstraintSystem n m) (X Y : Var m) :
    (packedReader ψ X Y).start.decode = (LabelReader.reader ψ X Y).start := by
  apply LabelReader.State.ext <;> simp [packedReader, packedReaderOf, PackedState.decode,
    LabelReader.reader_start, Finset.ext_iff, mem_derivedPairs]

/-- Decoding commutes with one transition. -/
theorem packedReader_step (ψ : ConstraintSystem n m) (X Y : Var m) (s : PackedState m) (a : Fin n) :
    ((packedReader ψ X Y).step s a).decode = (LabelReader.reader ψ X Y).step s.decode a := by
  apply LabelReader.State.ext
  · ext i
    simp only [PackedReader.step, packedReader, packedReaderOf, PackedState.decode, mem_decode,
      bit_image, LabelReader.reader_step, upperStep, Finset.mem_filter, Finset.mem_univ,
      true_and, upperRows_spec]
  · ext i
    simp only [PackedReader.step, packedReader, packedReaderOf, PackedState.decode, mem_decode,
      bit_image, LabelReader.reader_step, lowerStep, Finset.mem_filter, Finset.mem_univ,
      true_and, lowerRows_spec]
  · simp only [PackedReader.step, packedReader, packedReaderOf, PackedState.decode,
      LabelReader.reader_step]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact ready_spec ψ s)

/-- Packed acceptance is acceptance of the decoded state. -/
theorem packedReader_accept (ψ : ConstraintSystem n m) (X Y : Var m) (s : PackedState m) :
    (packedReader ψ X Y).accept s = true ↔ LabelReader.Accept ψ s.decode := by
  simp only [PackedReader.accept, packedReader, packedReaderOf, Bool.or_eq_true, ready_spec,
    meets_iff, bit_ofList, List.mem_map, LabelReader.Accept, PackedState.decode, mem_decode,
    or_assoc]
  exact or_congr_right (or_congr_right
    ⟨fun ⟨_, hi, p, hp, hpi⟩ => ⟨p, hp, hpi ▸ hi⟩, fun ⟨p, hp, hi⟩ => ⟨p.1, hi, p, hp, rfl⟩⟩)

/-- Decoding commutes with evaluation on every word. -/
theorem packedReader_eval (ψ : ConstraintSystem n m) (X Y : Var m) (w : List (Fin n)) :
    ((packedReader ψ X Y).machine.eval w).decode = (LabelReader.reader ψ X Y).eval w := by
  induction w using List.reverseRecOn with
  | nil => exact packedReader_start ψ X Y
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, DFA.eval_append_singleton]
    exact (packedReader_step ψ X Y _ a).trans
      (congrArg (fun s => (LabelReader.reader ψ X Y).step s a) ih)

/-- Bundle a packed reader as a `Reader`. -/
def PackedReader.toReader (r : PackedReader n (2 * k)) : Reader (Fin n) (PackedState (2 * k)) where
  dfa := r.machine
  admitted s t := admitted s t = true
  rejected := {s | r.accept s = false}

instance PackedReader.instDecidableAdmitted (r : PackedReader n (2 * k)) :
    DecidableRel r.toReader.admitted :=
  fun s t => inferInstanceAs (Decidable (admitted s t = true))

instance PackedReader.instDecidableRejected (r : PackedReader n (2 * k)) :
    DecidablePred (· ∈ r.toReader.rejected) :=
  fun s => inferInstanceAs (Decidable (r.accept s = false))

/-- Decoding preserves the entire hole language. -/
theorem packedReader_hole (ψ : ConstraintSystem n (2 * k)) (X Y : Var (2 * k)) (w : List (Fin n)) :
    (packedReader ψ X Y).toReader.IsHole w ↔ (LabelReader.toReader ψ X Y).IsHole w := by
  refine Reader.isHole_of_hom (R := (packedReader ψ X Y).toReader)
    (R' := LabelReader.toReader ψ X Y) PackedState.decode ?_ ?_ ?_ ?_ w
  · exact packedReader_start ψ X Y
  · exact packedReader_step ψ X Y
  · intro s
    change (packedReader ψ X Y).accept s = false ↔ ¬ LabelReader.Accept ψ s.decode
    rw [Bool.eq_false_iff, ← packedReader_accept ψ X Y s]
  · exact admitted_spec

/-- The packed reader of side `θ` of the query `ϕ ⊨? x ≤ y`. -/
abbrev packedSideReader (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) (θ : Side) :
    PackedReader n (2 * k) :=
  packedReader (signed c ϕ) (Spine.sideQuery x y θ).1 (Spine.sideQuery x y θ).2

/-- The packed side reader has the holes of the label reader of that side. -/
theorem packedSideReader_hole (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (θ : Side) (w : List (Fin n)) :
    (packedSideReader c ϕ x y θ).toReader.IsHole w ↔ SideHole c ϕ x y θ w :=
  packedReader_hole _ _ _ w

/-- The packed readers of both query sides, sharing one closure, one transpose, and one set
of transition matrices. -/
def packedSideReaders (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) :
    PackedReader n (2 * k) × PackedReader n (2 * k) :=
  let d := derivedRows (signed c ϕ)
  let di := inverseRows d
  let l := packedReaderOf (signed c ϕ) d di (sv x false) (sv y false)
  (l, { l with start := ⟨d (sv y true), di (sv x true), false⟩ })

/-- The shared pair consists of the two packed side readers. -/
theorem packedSideReaders_eq (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) :
    packedSideReaders c ϕ x y =
      (packedSideReader c ϕ x y .left, packedSideReader c ϕ x y .right) := rfl

end DeciNSSE.Checker
