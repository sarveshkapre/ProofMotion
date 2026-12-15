import ProofMotion.Wire

/-- One compact PM wire request on stdin. See pm.py for named public requests. -/
def main : IO UInt32 := do
  let line ← (← IO.getStdin).getLine
  if line.utf8ByteSize > 4194304 then
    IO.eprintln "input exceeds 4 MiB"
    return 2
  match Lean.Json.parse line >>= ProofMotion.Wire.run with
  | .ok j => IO.println j.compress; return 0
  | .error e => IO.eprintln e; return 2
