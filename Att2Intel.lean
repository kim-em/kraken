module

-- Parses AT&T syntax assembly into Kraken's Lean format and then prints it as Intel syntax, or with
-- `--att` back as AT&T syntax.
import Kraken.X64.Parser
import Kraken.X64.PrintIntel
import Kraken.X64.PrintATT

open Kraken.X64.Parser

public def main (args : List String) : IO UInt32 := do
  let (att, args) := match args with
    | "--att" :: args => (true, args)
    | args => (false, args)
  if args.isEmpty then
    IO.eprintln "Usage: att2intel [--att] <assembly.S>"
    return 1

  let asmCode ← IO.FS.readFile args[0]!

  try
    let prog ← Kraken.X64.Parser.parse asmCode
    if att then
      IO.println (Kraken.X64.toATT prog)
      return 0
    IO.println ".intel_syntax noprefix"
    for d in prog do
      IO.println (toString d)
    return 0
  catch e =>
    IO.eprintln s!"Parse Error: {e}"
    return 1
