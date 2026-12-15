import DeciNSSE.Checker.PackedCheck

/-! # Searching the two signed rows

A cheap breadth-first pass tries one word per distinct pair of rows. This
can miss a witness because different words have different suffixes. A second
search keeps those comparisons incrementally, and the prover closes a finite
cover or learns a period from a failed candidate. All three prune a prefix
as soon as its own demands conflict. Every answer is checked in `Solver`.
-/

namespace DeciNSSE.Solver.Search

open Certificates Checker UpperBound

variable {n k : ℕ}

/-- A candidate has no proof until it passes a checker. -/
inductive Candidate (n : ℕ) where
  /-- A candidate refutation. -/
  | refutation (certificate : Refutation n)
  /-- A candidate entailment certificate. -/
  | entailment (certificate : Entailment n)

/-- A word that escapes the current cover either passes or supplies periods
to add. Each period starts at a cut whose targets conflict with a later row. -/
private def refineCover (p : PathIndex n k) (w : Word n) (lassos : List (Lasso (Fin n))) :
    Option (List (Lasso (Fin n))) := Id.run do
  let cuts := p.cuts w
  let mut out := lassos
  for e in [:w.length + 1] do
    if he : e < w.length + 1 then
      for i in [:e] do
        if hi : i < e then
          let source := cuts[i]
          if conflict source cuts[e] && (w.drop e).isPrefixOf (w.drop i) then
            let period := (w.drop i).take (e - i)
            if !out.any (fun l => l.period == period && p.eval l.stem == source) then
              out := ⟨w.take i, period⟩ :: out
  return if out.length == lassos.length then none else some out

/-- Breadth-first exploration of the same cover transitions used for verification. -/
structure Prover (n k : ℕ) where
  lassos : List (Lasso (Fin n))
  queue : Array (CoverState n k × Word n)
  seen : Std.HashSet (CoverState n k)
  cursor : ℕ := 0

private def newProver (p : PathIndex n k) (ls : List (Lasso (Fin n))) : Prover n k :=
  let s := initial p ls
  ⟨ls, #[(s, [])], .emptyWithCapacity |>.insert s, 0⟩

private def proverTurn (p : PathIndex n k) (window : ℕ) (pr : Prover n k) :
    Prover n k × Option (Sum (Word n) (Cover (Fin n))) := Id.run do
  -- A positive window distinguishes many paths. Enable it only if a
  -- terminal comparison alone failed to cover a candidate.
  let window := if pr.lassos.isEmpty then 0 else window
  if h : pr.cursor < pr.queue.size then
    let (s, w) := pr.queue[pr.cursor]
    if !decide (Covered p s) then
      match refineCover p w pr.lassos with
      | none => return (pr, some (.inl w))
      | some ls => return (newProver p ls, none)
    let mut pr := {pr with cursor := pr.cursor + 1}
    if !p.blocked s.cut then
      for a in List.finRange n do
        let t := Certificates.step p window pr.lassos s a
        if !pr.seen.contains t then
          pr := {pr with queue := pr.queue.push (t, w ++ [a]), seen := pr.seen.insert t}
    return (pr, none)
  else
    return (pr, some (.inr ⟨window, pr.lassos, pr.queue.toList.map Prod.snd⟩))

/-- Bit g records a conflicting pair at distance g whose suffixes still match. -/
structure Node (n k : ℕ) where
  word : Array (Fin n)
  cut : Cut k
  cuts : Array (Cut k)
  periods : Nat

/-- The iterative-deepening refuter: the current depth and the depth-first stack. -/
structure Refuter (n k : ℕ) where
  depth : ℕ := 0
  stack : List (Node n k)

private def root (r : PathIndex n k) : Node n k := ⟨#[], r.start, #[r.start], 0⟩

private def refuterTurn (r : PathIndex n k) (d : Refuter n k) :
    Refuter n k × Option (Word n) := Id.run do
  match d.stack with
  | [] => return (⟨d.depth + 1, [root r]⟩, none)
  | s :: rest =>
    let mut d := {d with stack := rest}
    if r.blocked s.cut then return (d, none)
    if !r.hasChild s.cut && s.periods == 0 then return (d, some s.word.toList)
    if s.word.size < d.depth then
      for a in (List.finRange n).reverse do
        let q := r.step s.cut a
        if r.blocked q then continue
        -- Keep old gaps only while their two suffixes still agree.
        let mut periods := 0
        for gap in [1:s.word.size + 1] do
          if s.periods.testBit gap && s.word[s.word.size - gap]? == some a then
            periods := periods ||| (1 <<< gap)
        -- At the new endpoint the empty suffix matches every earlier cut.
        for j in [:s.cuts.size] do
          if hj : j < s.cuts.size then
            if conflict s.cuts[j] q then
              periods := periods ||| (1 <<< (s.word.size + 1 - j))
        d := {d with stack := ⟨s.word.push a, q, s.cuts.push q, periods⟩ :: d.stack}
    return (d, none)

/-- Breadth-first search over distinct cuts, with a witness word for each state. -/
structure CutBFS (n k : ℕ) where
  queue : Array (Cut k × Word n)
  seen : Std.HashSet (Cut k)
  cursor : ℕ := 0

private def cutBFSTurn (r : PathIndex n k) (s : CutBFS n k) :
    CutBFS n k × Option (Word n) := Id.run do
  if hcur : s.cursor < s.queue.size then
    let (q, w) := s.queue[s.cursor]
    if r.blocked q then return ({s with cursor := s.cursor + 1}, none)
    if !r.hasChild q && checkPathPacked r w then return (s, some w)
    let mut s := {s with cursor := s.cursor + 1}
    for a in List.finRange n do
      let t := r.step q a
      if !r.blocked t && !s.seen.contains t then
        s := {s with queue := s.queue.push (t, w ++ [a]), seen := s.seen.insert t}
    return (s, none)
  else
    return (s, none)

/-- The three searches of one side, and the cover found by the prover, if any. -/
structure SideSearch (n k : ℕ) where
  paths : PathIndex n k
  prover : Prover n k
  refuter : Refuter n k
  cutBFS : CutBFS n k
  cover : Option (Cover (Fin n)) := none

private def newSide (r : PathIndex n k) : SideSearch n k :=
  ⟨r, newProver r [], ⟨0, [root r]⟩,
    ⟨#[(r.start, [])], .emptyWithCapacity |>.insert r.start, 0⟩, none⟩

private def sideTurn (s : SideSearch n k) (window turn : ℕ) :
    SideSearch n k × Option (Word n) := Id.run do
  if s.cover.isSome then return (s, none)
  match turn % 3 with
  | 0 =>
    let (cutBFS, w) := cutBFSTurn s.paths s.cutBFS
    return ({s with cutBFS}, w)
  | 1 =>
    let (prover, result) := proverTurn s.paths window s.prover
    match result with
    | none => return ({s with prover}, none)
    | some (.inl w) => return ({s with prover}, some w)
    | some (.inr cover) => return ({s with prover, cover := some cover}, none)
  | _ =>
    let (refuter, w) := refuterTurn s.paths s.refuter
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
  let paths := bothPaths c ϕ x y
  interleave window fuel 0 (newSide paths.1) (newSide paths.2)

end DeciNSSE.Solver.Search
