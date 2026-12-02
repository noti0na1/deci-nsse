import DeciNSSE.CLI.Json

/-! # The certificate checking command

`nsse-check problem.json certificate.json` parses the problem and the certificate
with `CLI.Json` and verifies the certificate using the packed checkers of
`Checker.PackedCheck`.
-/

namespace DeciNSSE.CLI.CheckMain

private def usage : String :=
  "usage: nsse-check problem.json certificate.json"

private def helpText : String :=
  s!"{usage}\n\n" ++
  "Verify a standalone certificate or the `certificate` field of an `nsse` JSON output.\n" ++
  "Prints VERIFIED to stdout and exits 0 on acceptance; prints diagnostics to stderr on failure."

/-- Read a problem and a certificate, given alone or as the `certificate` field
of an `nsse` result; return a nonzero status on rejection. -/
def run (args : List String) : IO UInt32 := do
  try
    match args with
    | ["-h"] | ["--help"] =>
      IO.println helpText
      return 0
    | [problemPath, certificatePath] =>
      let problemText ← IO.FS.readFile problemPath
      let certificateText ← IO.FS.readFile certificatePath
      let result := do
        let p ← DeciNSSE.CLI.Json.parseProblem (← Lean.Json.parse problemText)
        let j ← Lean.Json.parse certificateText
        DeciNSSE.CLI.Json.verify p ((j.getObjVal? "certificate").toOption.getD j)
      match result with
      | .ok () => IO.println "VERIFIED"; return 0
      | .error reason => IO.eprintln s!"REJECTED: {reason}"; return 1
    | _ =>
      IO.eprintln usage
      return 2
  catch e =>
    IO.eprintln s!"ERROR: {e}"
    return 2

end DeciNSSE.CLI.CheckMain

def main : List String → IO UInt32 := DeciNSSE.CLI.CheckMain.run
