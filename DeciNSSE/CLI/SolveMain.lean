import DeciNSSE.Solver
import DeciNSSE.CLI.Json

/-! # The certifying solver command

`nsse [OPTIONS] problem.json` prints a checked answer, its certificate, and
regular countermodel graphs for a negative answer. Options (`--fuel N`,
`--window N`, `--no-countermodel`, `--help`) are accepted in any position.
-/

namespace DeciNSSE.CLI.SolveMain

open Lean CLI.Json

variable {n k : ℕ}

/-- Serialize the proof data of a solver result; proof terms themselves are erased. -/
def resultToJson {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {x y : Var k}
    (r : Result c ϕ x y) : Json :=
  let common := [("answer", toJson r.answer), ("used_fallback", toJson r.usedFallback)]
  match r.evidence with
  | .entailed cert _ => Json.mkObj (common ++ [("certificate", entailmentToJson cert)])
  | .complete _ =>
    Json.mkObj (common ++ [("certificate", Json.mkObj [("kind", toJson "complete")])])
  | .refuted cert _ model => Json.mkObj (common ++ [
      ("certificate", refutationToJson cert)] ++
      match model with
      | some m => [("countermodel", toJson ((List.finRange k).map fun z => graphToJson (m.graphs z)))]
      | none => [])

private def usage : String :=
  "usage: nsse [--fuel N] [--window N] [--no-countermodel] problem.json"

private def helpText : String :=
  s!"{usage}\n\n" ++
  "Options:\n" ++
  "  --fuel N             Search turn budget before complete fallback (default: 100000)\n" ++
  "  --window N           Lookahead window beyond terminal comparisons in covers (default: 0)\n" ++
  "  --no-countermodel    Skip regular countermodel extraction on refutations\n" ++
  "  -h, --help           Show this help message"

/-- Command-line options: problem file, search fuel, terminal window, countermodel flag. -/
private structure Options where
  path : Option String := none
  fuel : ℕ := 100000
  window : ℕ := 0
  withModel : Bool := true
  showHelp : Bool := false

private def natArg (name v : String) : Except String ℕ :=
  match v.toNat? with
  | some n => .ok n
  | none => .error s!"{name} must be a natural number"

private def parseArgs (o : Options) : List String → Except String Options
  | [] => .ok o
  | "-h" :: _ | "--help" :: _ => .ok { o with showHelp := true }
  | "--fuel" :: v :: rest => do parseArgs { o with fuel := ← natArg "fuel" v } rest
  | ["--fuel"] => .error "--fuel requires a natural number"
  | "--window" :: v :: rest => do parseArgs { o with window := ← natArg "window" v } rest
  | ["--window"] => .error "--window requires a natural number"
  | "--no-countermodel" :: rest => parseArgs { o with withModel := false } rest
  | arg :: rest =>
    if arg.startsWith "-" then
      .error s!"unknown option: {arg}\n{usage}"
    else match o.path with
      | none => parseArgs { o with path := some arg } rest
      | some _ => .error s!"unexpected extra argument: {arg}\n{usage}"

/-- Parse options, read a problem, solve it, and print a single JSON result. -/
def run (args : List String) : IO UInt32 := do
  try
    let o ← match parseArgs {} args with
      | .ok o => pure o
      | .error e => IO.eprintln e; return 2
    if o.showHelp then
      IO.println helpText
      return 0
    let path ← match o.path with
      | some p => pure p
      | none => IO.eprintln usage; return 2
    let text ← IO.FS.readFile path
    let p ← match (Lean.Json.parse text >>= parseProblem) with
      | .ok p => pure p
      | .error e => IO.eprintln e; return 2
    let start ← IO.monoMsNow
    let result := solveWithFuel p.variance p.constraints p.x p.y o.fuel o.window o.withModel
    let serialized := (resultToJson result).compress
    let elapsed ← IO.monoMsNow
    IO.println serialized
    IO.eprintln s!"elapsed_ms={elapsed - start}"
    return 0
  catch e =>
    IO.eprintln s!"ERROR: {e}"
    return 2

end DeciNSSE.CLI.SolveMain

def main : List String → IO UInt32 := DeciNSSE.CLI.SolveMain.run
