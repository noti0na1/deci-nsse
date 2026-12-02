import DeciNSSE.Checker.PackedCheck
import Lean.Data.Json

/-! # JSON problems, certificates, and countermodel graphs

The JSON parser, serializer, and verifier shared by `nsse-check` (`CLI.CheckMain`)
and `nsse` (`CLI.SolveMain`).

A problem object specifies `k`, `variance` (or `arity`), `lits`, and optional `x`/`y`.
Certificates are:
- `{"kind": "unsat"}`
- `{"kind": "refutation", "side": "left" | "right", "word": [...]}`
- `{"kind": "entailment", "left": <Cover>, "right": <Cover>}`
where each `<Cover>` has `window`, `lassos` (`[{"stem": [...], "period": [...]}, ...]`),
and `state_witnesses` (`[[...], ...]`).
-/

namespace DeciNSSE.CLI.Json

open Lean Certificates

/-- A parsed problem retains the bounds in the types of all indices. -/
structure Problem where
  n : ℕ
  k : ℕ
  variance : Fin n → Bool
  constraints : ConstraintSystem n k
  x : Var k
  y : Var k

private def array (j : Json) : Except String (List Json) :=
  Array.toList <$> j.getArr?

private def field (j : Json) (key : String) : Except String Json :=
  j.getObjVal? key

private def boundNat (n i : ℕ) : Except String (Fin n) :=
  if h : i < n then return ⟨i, h⟩
  else throw (if n = 0 then s!"index {i} out of bounds (domain is empty)"
    else s!"index {i} is outside 0..{n - 1}")

private def index (n : ℕ) (j : Json) : Except String (Fin n) := do
  boundNat n (← j.getNat?)

private def word (n : ℕ) (j : Json) : Except String (List (Fin n)) := do
  (← array j).mapM (index n)

private def children (n k : ℕ) (js : List Json) : Except String (Fin n → Var k) := do
  let xs ← js.mapM (index k)
  if h : xs.length = n then
    return fun i => xs.get ⟨i.val, by omega⟩
  else throw s!"expected {n} constructor arguments, got {xs.length}"

private def literal (n k : ℕ) (j : Json) : Except String (Lit n k) := do
  match ← array j with
  | op :: root :: args =>
    let op ← op.getStr?
    let root ← index k root
    match op with
    | "bot" =>
      if args.isEmpty then return .eqBot root else throw "bot takes one variable"
    | "top" =>
      if args.isEmpty then return .eqTop root else throw "top takes one variable"
    | "le" => return .leF root (← children n k args)
    | "ge" => return .fLe (← children n k args) root
    | _ => throw s!"unknown literal: {op}"
  | _ => throw "a literal needs an operator and a variable"

private def optionalNat (j : Json) (key : String) (fallback : ℕ) : Except String ℕ :=
  match j.getObjVal? key with
  | .ok v => v.getNat?
  | .error _ => .ok fallback

/-- Parse the problem format, rejecting invalid indices and variances. -/
def parseProblem (j : Json) : Except String Problem := do
  let k ← (← field j "k").getNat?
  let variance ← match j.getObjVal? "variance" with
    | .ok v => (← array v).mapM fun a => do
      match ← a.getNat? with
      | 0 => return false
      | 1 => return true
      | _ => throw "variance entries must be 0 or 1"
    | .error _ => pure (List.replicate (← optionalNat j "arity" 2) false)
  let n := variance.length
  let arity ← optionalNat j "arity" n
  if arity != n then throw "arity and variance length disagree"
  let constraints ← (← array (← field j "lits")).mapM (literal n k)
  let x ← boundNat k (← optionalNat j "x" 0)
  let y ← boundNat k (← optionalNat j "y" 1)
  return ⟨n, k, fun i => variance.get i, constraints, x, y⟩

private def parseLasso (n : ℕ) (j : Json) : Except String (Lasso (Fin n)) := do
  let stem ← word n (← field j "stem")
  let period ← word n (← field j "period")
  return ⟨stem, period⟩

private def parseCover (n : ℕ) (j : Json) : Except String (Cover (Fin n)) := do
  return ⟨← (← field j "window").getNat?,
    ← (← array (← field j "lassos")).mapM (parseLasso n),
    ← (← array (← field j "state_witnesses")).mapM (word n)⟩

/-- Parse and verify a certificate for the given problem using the packed checkers. -/
def verify (p : Problem) (j : Json) : Except String Unit := do
  match ← (← field j "kind").getStr? with
  | "unsat" =>
    if Checker.checkEntailmentPacked p.variance p.constraints p.x p.y .unsat then
      return ()
    else throw "unsatisfiability check failed"
  | "refutation" =>
    let side ← match ← (← field j "side").getStr? with
      | "left" => pure Side.left
      | "right" => pure Side.right
      | _ => throw "side must be \"left\" or \"right\""
    let w ← word p.n (← field j "word")
    if Checker.checkRefutationPacked p.variance p.constraints p.x p.y ⟨side, w⟩ then
      return ()
    else throw "refutation check failed: system unsatisfiable or word is not a hole"
  | "entailment" =>
    let left ← parseCover p.n (← field j "left")
    let right ← parseCover p.n (← field j "right")
    if Checker.checkEntailmentPacked p.variance p.constraints p.x p.y
        (.cover left right) then
      return ()
    else throw ("cover check failed: invalid lasso, missing initial state, uncovered state, " ++
      "or missing successor")
  | kind => throw s!"unknown certificate kind: {kind}"

/-- Serialize a word over `Fin n` as a JSON array of natural numbers. -/
def wordToJson {n : ℕ} (w : List (Fin n)) : Json :=
  toJson (w.map Fin.val)

/-- Serialize a lasso (`stem` and `period`). -/
def lassoToJson {n : ℕ} (r : Lasso (Fin n)) : Json :=
  Json.mkObj [("stem", wordToJson r.stem), ("period", wordToJson r.period)]

/-- Serialize a side covering automaton certificate. -/
def coverToJson {n : ℕ} (c : Cover (Fin n)) : Json :=
  Json.mkObj [
    ("window", toJson c.window),
    ("lassos", toJson (c.lassos.map lassoToJson)),
    ("state_witnesses", toJson (c.stateWitnesses.map wordToJson))]

/-- Serialize an entailment certificate. -/
def entailmentToJson {n : ℕ} : Entailment n → Json
  | .unsat => Json.mkObj [("kind", toJson "unsat")]
  | .cover l r => Json.mkObj [
      ("kind", toJson "entailment"),
      ("left", coverToJson l),
      ("right", coverToJson r)]

/-- Serialize a refutation certificate. -/
def refutationToJson {n : ℕ} (cert : Refutation n) : Json :=
  Json.mkObj [
    ("kind", toJson "refutation"),
    ("side", toJson (match cert.side with | .left => "left" | .right => "right")),
    ("word", wordToJson cert.word)]

/-- Serialize a finite regular tree graph. -/
def graphToJson {n : ℕ} (g : TreeGraph n) : Json :=
  Json.mkObj [
    ("root", toJson g.root.val),
    ("nodes", toJson ((List.finRange g.size).map fun p =>
      match g.label p with
      | .bot => toJson [toJson "B"]
      | .top => toJson [toJson "T"]
      | .f => toJson (toJson "F" :: (List.finRange n).map fun a => toJson (g.child p a).val)))]

end DeciNSSE.CLI.Json
