import DeciNSSE.Certificates
import DeciNSSE.Checker.Reader

/-! # Certificate search

A breadth-first state search, an iterative-deepening refuter, and a refining
covering-automaton prover take turns on both sides. Fuel bounds the number of
search turns.

## Main declarations

- `Solver.Search.StateBFS`, `Solver.Search.Refuter`, `Solver.Search.Prover`:
  the three searches of one side.
- `Solver.Search.search`: the interleaved search on both sides, which returns a
  candidate certificate or nothing.
-/

namespace DeciNSSE.Solver.Search

open Certificates Checker

variable {n k : ℕ}

/-- Words over the letters `Fin n`. -/
abbrev Word (n : ℕ) := List (Fin n)

/-- Packed reader states over the `2 * k` signed variables. -/
abbrev Q (k : ℕ) := PackedState (2 * k)

/-- A candidate has no proof until it passes a checker. -/
inductive Candidate (n : ℕ) where
  /-- A candidate refutation. -/
  | refutation (certificate : Refutation n)
  /-- A candidate entailment certificate. -/
  | entailment (certificate : Entailment n)

private local instance {α β : Type} [Ord α] [Ord β] : Ord (α × β) := lexOrd

private def dedupSorted {α : Type} [BEq α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x == y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)

private def canonical {α : Type} [BEq α] [Ord α] (xs : List α) : List α :=
  dedupSorted (xs.mergeSort (fun x y => compare x y != .gt))

/-- All prefix reader states along `w`, including the initial state. -/
def trace (r : PackedReader n (2 * k)) (w : Word n) : Array (Q k) :=
  (w.foldl (fun (q, qs) a =>
    let q' := r.step q a
    (q', qs.push q')) (r.start, #[r.start])).2

private def comparisonsOf (w : Word n) (qs : Array (Q k)) : List (ℕ × ℕ) := Id.run do
  let mut out := []
  for e in [:qs.size] do
    if he : e < qs.size then
      for s in [:e] do
        if hs : s < qs.size then
          if admitted qs[s] qs[e] && (w.drop e).isPrefixOf (w.drop s) then
            out := (s, e) :: out
  return out

/-- All admitted suffix comparisons of a word. -/
def comparisons (r : PackedReader n (2 * k)) (w : Word n) : List (ℕ × ℕ) :=
  comparisonsOf w (trace r w)

private def hole (r : PackedReader n (2 * k)) (w : Word n) : Bool :=
  let qs := trace r w
  let last := qs.back?.getD r.start
  !(r.accept last) && (comparisonsOf w qs).isEmpty

/-- A lasso stores its stem target state and the lasso data used in the certificate. -/
structure SearchLasso (n k : ℕ) where
  /-- Reader state reached by `certificate.stem`. -/
  source : Q k
  /-- The lasso (`stem`, `period`) recorded in the certificate. -/
  certificate : Lasso (Fin n)

instance : Inhabited (SearchLasso n k) := ⟨⟨default, ⟨[], []⟩⟩⟩

/-- An active cursor inside a lasso's period during cover-automaton search. -/
structure ActiveLasso where
  /-- Index into the prover's lasso array. -/
  lassoIdx : ℕ
  /-- Current character offset within the period. -/
  offset : ℕ
  /-- Whether at least one full period has already been completed. -/
  wrapped : Bool
  deriving DecidableEq, BEq, Hashable, Ord, Inhabited

/-- Memory of the reader, terminal comparisons, and active lasso cursors. -/
structure SearchCoverState (n k : ℕ) where
  reader : Q k
  roots : List (Q k × Word n)
  pendingSuffixes : List (Word n)
  active : List ActiveLasso
  deriving BEq, Hashable, Inhabited

private def starts (ls : Array (SearchLasso n k)) (q : Q k) : List ActiveLasso :=
  (List.finRange ls.size).filterMap fun j =>
    if ls[j].source == q then some ⟨j.val, 0, false⟩ else none

private def initial (r : PackedReader n (2 * k)) (ls : Array (SearchLasso n k)) :
    SearchCoverState n k :=
  ⟨r.start, [], [], starts ls r.start⟩

private def covered (r : PackedReader n (2 * k)) (s : SearchCoverState n k) : Bool :=
  r.accept s.reader || !s.pendingSuffixes.isEmpty || s.active.any (·.wrapped)

private def step (r : PackedReader n (2 * k)) (b : ℕ) (ls : Array (SearchLasso n k))
    (s : SearchCoverState n k) (letter : Fin n) : SearchCoverState n k := Id.run do
  let q := r.step s.reader letter
  let roots := canonical ((s.reader, [letter].take b) ::
    s.roots.map (fun p => (p.1, (p.2 ++ [letter]).take b)))
  let tails := s.pendingSuffixes.filterMap fun t => match t with
    | [] => none
    | c :: t => if c == letter then some t else none
  let fresh := roots.filterMap fun p =>
    if admitted p.1 q then some ((List.replicate b p.2).flatten.take b) else none
  let active := s.active.filterMap fun a =>
    match ls[a.lassoIdx]? with
    | none => none
    | some l =>
      let v := l.certificate.period
      if v[a.offset]? == some letter then
        let done := a.offset + 1 == v.length
        some ⟨a.lassoIdx, if done then 0 else a.offset + 1, a.wrapped || done⟩
      else none
  return ⟨q, roots, canonical (tails ++ fresh), canonical (active ++ starts ls q)⟩

/-- Breadth-first covering-automaton traversal with state witness words. -/
structure Prover (n k : ℕ) where
  lassos : Array (SearchLasso n k)
  queue : Array (SearchCoverState n k × Word n)
  seen : Std.HashSet (SearchCoverState n k)
  cursor : ℕ := 0

private def newProver (r : PackedReader n (2 * k)) (ls : Array (SearchLasso n k)) : Prover n k :=
  let s := initial r ls
  ⟨ls, #[(s, [])], .emptyWithCapacity |>.insert s, 0⟩

private def proverTurn (r : PackedReader n (2 * k)) (window : ℕ) (p : Prover n k) :
    Prover n k × Option (Sum (Word n) (Cover (Fin n))) := Id.run do
  if hcur : p.cursor < p.queue.size then
    let (s, w) := p.queue[p.cursor]
    if !covered r s then
      let qs := trace r w
      let cs := comparisonsOf w qs
      if cs.isEmpty then return (p, some (.inl w))
      let mut lassos := p.lassos
      for (a, b) in cs do
        if ha : a < qs.size then
          let source := qs[a]
          let period := (w.drop a).take (b - a)
          if !lassos.any (fun l => l.source == source && l.certificate.period == period) then
            lassos := lassos.push ⟨source, ⟨w.take a, period⟩⟩
      return (newProver r lassos, none)
    let mut p := {p with cursor := p.cursor + 1}
    for a in List.finRange n do
      let t := step r window p.lassos s a
      if !p.seen.contains t then
        p := {p with queue := p.queue.push (t, w ++ [a]), seen := p.seen.insert t}
    return (p, none)
  else
    return (p, some (.inr ⟨window, p.lassos.toList.map (·.certificate),
      p.queue.toList.map (·.2)⟩))

/-- A depth-first node stores the current state, prefix states, and active-period mask. -/
structure Node (n k : ℕ) where
  word : Array (Fin n)
  state : Q k
  run : Array (Q k)
  periods : Nat

/-- The iterative-deepening refuter: the current depth and the depth-first stack. -/
structure Refuter (n k : ℕ) where
  depth : ℕ := 0
  stack : List (Node n k)

private def root (r : PackedReader n (2 * k)) : Node n k := ⟨#[], r.start, #[r.start], 0⟩

private def refuterTurn (r : PackedReader n (2 * k)) (d : Refuter n k) :
    Refuter n k × Option (Word n) := Id.run do
  match d.stack with
  | [] => return (⟨d.depth + 1, [root r]⟩, none)
  | s :: rest =>
    let mut d := {d with stack := rest}
    if !r.accept s.state && s.periods == 0 then return (d, some s.word.toList)
    if s.word.size < d.depth && !s.state.latched then
      for a in (List.finRange n).reverse do
        let q := r.step s.state a
        let mut periods := 0
        for gap in [1:s.word.size + 1] do
          if s.periods.testBit gap && s.word[s.word.size - gap]? == some a then
            periods := periods ||| (1 <<< gap)
        for j in [:s.run.size] do
          if hj : j < s.run.size then
            if admitted s.run[j] q then
              periods := periods ||| (1 <<< (s.word.size + 1 - j))
        d := {d with stack := ⟨s.word.push a, q, s.run.push q, periods⟩ :: d.stack}
    return (d, none)

/-- Breadth-first search over reader states, with a witness word for each state. -/
structure StateBFS (n k : ℕ) where
  queue : Array (Q k × Word n)
  seen : Std.HashSet (Q k)
  cursor : ℕ := 0

private def stateBFSTurn (r : PackedReader n (2 * k)) (s : StateBFS n k) :
    StateBFS n k × Option (Word n) := Id.run do
  if hcur : s.cursor < s.queue.size then
    let (q, w) := s.queue[s.cursor]
    if !r.accept q && hole r w then return (s, some w)
    let mut s := {s with cursor := s.cursor + 1}
    for a in List.finRange n do
      let t := r.step q a
      if !s.seen.contains t then
        s := {s with queue := s.queue.push (t, w ++ [a]), seen := s.seen.insert t}
    return (s, none)
  else
    return (s, none)

/-- The three searches of one side, and the cover found by the prover, if any. -/
structure SideSearch (n k : ℕ) where
  reader : PackedReader n (2 * k)
  prover : Prover n k
  refuter : Refuter n k
  stateBFS : StateBFS n k
  cover : Option (Cover (Fin n)) := none

private def newSide (r : PackedReader n (2 * k)) : SideSearch n k :=
  ⟨r, newProver r #[], ⟨0, [root r]⟩,
    ⟨#[(r.start, [])], .emptyWithCapacity |>.insert r.start, 0⟩, none⟩

private def sideTurn (s : SideSearch n k) (window turn : ℕ) :
    SideSearch n k × Option (Word n) := Id.run do
  if s.cover.isSome then return (s, none)
  match turn % 3 with
  | 0 =>
    let (stateBFS, w) := stateBFSTurn s.reader s.stateBFS
    return ({s with stateBFS}, w)
  | 1 =>
    let (prover, result) := proverTurn s.reader window s.prover
    match result with
    | none => return ({s with prover}, none)
    | some (.inl w) => return ({s with prover}, some w)
    | some (.inr cover) => return ({s with prover, cover := some cover}, none)
  | _ =>
    let (refuter, w) := refuterTurn s.reader s.refuter
    return ({s with refuter}, w)

private def interleave (window : ℕ) : ℕ → ℕ → SideSearch n k → SideSearch n k →
    Option (Candidate n)
  | 0, _, _, _ => none
  | fuel + 1, turn, l, r =>
    let (l, lw) := sideTurn l window turn
    let (r, rw) := sideTurn r window turn
    match lw, rw, l.cover, r.cover with
    | some w, _, _, _ => some (.refutation ⟨.left, w⟩)
    | _, some w, _, _ => some (.refutation ⟨.right, w⟩)
    | _, _, some lc, some rc => some (.entailment (.cover lc rc))
    | _, _, _, _ => interleave window fuel (turn + 1) l r

/-- Fairly interleave the three searches on each side. -/
def search (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (fuel : ℕ) (window : ℕ := 0) : Option (Candidate n) :=
  let readers := packedSideReaders c ϕ x y
  interleave window fuel 0 (newSide readers.1) (newSide readers.2)

end DeciNSSE.Solver.Search
