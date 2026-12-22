module

/-
KrakenRunnerAArch64 - Run AArch64 assembly instructions through Kraken Semantics and obtain results as json.

Usage: krakenrunner_aarch64 <assembly.S> [init_regs.json]
       krakenrunner_aarch64 --outcomes <assembly.S> [init_regs.json]  (every outcome of a run with choices)
       krakenrunner_aarch64 --generate < request.json         (random sequences that Kraken deems deterministic)
       krakenrunner_aarch64 --batch < sequences.json            (predict final states for a JSON array of sequences)
       krakenrunner_aarch64 --check-reads <seed> <count>        (check the registers each instruction reads)
       krakenrunner_aarch64 --lines <assembly.S>                (where the directives and instructions are)

Arguments:
- assembly.S: Assembly source file
- init_regs.json: Optional JSON file providing initial register values

Output:
- Json formatted Machine state of Kraken after running the assembly; with `--outcomes`, every final state
  (`states`, each with its UNKNOWN values all zeros, and in `alt` all ones), every error (`errors`), and
  whether a store-exclusive reached its labelled outcome (`labelled`). With `--lines`, the lines (from 1)
  that Kraken drops as directives (`directives`), and for each instruction, the line and column (from 0)
  where it starts and the line where it ends (`instructions`).
-/

import Kraken.AArch64.LabelSet
import Kraken.AArch64.Parser
import Kraken.AArch64.Print
import Kraken.AArch64.Semantics
import Kraken.Fuzzer
meta import Kraken.AArch64.LabelSet
meta import Kraken.Fuzzer
public meta import Lean.Elab.Term

open Lean Kraken.Fuzzer Kraken.AArch64

structure StateSummary where
  regs : List (String × UInt64)
  flags : List (String × Bool)
  /-- The bytes of the stack mapping, `stackSize` bytes below `stackLocation`. -/
  mem : List UInt8

instance : ToJson StateSummary where
  toJson s :=
    let regs := s.regs.map (fun (k, v) => (k, Json.num v.toNat))
    let flags := s.flags.map (fun (k, v) => (k, toJson v))
    Json.mkObj [
      ("regs", Json.mkObj regs),
      ("flags", Json.mkObj flags),
      ("mem", toJson (s.mem.map (·.toNat)))
    ]

-- Map the stack at a 16B/256B-aligned address that fits within qemu-aarch64's guest
-- address space when linked with `--section-start=.stack=...`.
def stackLocation : UInt64 := 0xcafe200

def summarize (s : MachineData) : StateSummary :=
  let r := s.regs
  let f := s.status
  { regs := [("x0", r.X0), ("x1", r.X1), ("x2", r.X2), ("x3", r.X3),
             ("x4", r.X4), ("x5", r.X5), ("x6", r.X6), ("x7", r.X7),
             ("x8", r.X8), ("x9", r.X9), ("x10", r.X10), ("x11", r.X11),
             ("x12", r.X12), ("x13", r.X13), ("x14", r.X14), ("x15", r.X15),
             ("x16", r.X16), ("x17", r.X17), ("x18", r.X18), ("x19", r.X19),
             ("x20", r.X20), ("x21", r.X21), ("x22", r.X22), ("x23", r.X23),
             ("x24", r.X24), ("x25", r.X25), ("x26", r.X26), ("x27", r.X27),
             ("x28", r.X28), ("x29", r.X29), ("x30", r.X30), ("sp", r.SP)],
    flags := [("n", f.n), ("z", f.z), ("c", f.c), ("v", f.v)],
    mem := readStack stackLocation (s.dmem.union s.unknownMem) }

def initData : MachineData := {regs := {SP := stackLocation}, dmem := initStack stackLocation}

def parseInitRegs (jsonStr : String) : Except String Reg64s := do
  let json ← Json.parse jsonStr
  let getVal (k : String) (d : UInt64 := 0) : UInt64 :=
    match json.getObjValAs? Nat k with
    | .ok v => v.toUInt64
    | .error _ => d

  return {
    X0 := getVal "x0",   X1 := getVal "x1",   X2 := getVal "x2",   X3 := getVal "x3",
    X4 := getVal "x4",   X5 := getVal "x5",   X6 := getVal "x6",   X7 := getVal "x7",
    X8 := getVal "x8",   X9 := getVal "x9",   X10 := getVal "x10", X11 := getVal "x11",
    X12 := getVal "x12", X13 := getVal "x13", X14 := getVal "x14", X15 := getVal "x15",
    X16 := getVal "x16", X17 := getVal "x17", X18 := getVal "x18", X19 := getVal "x19",
    X20 := getVal "x20", X21 := getVal "x21", X22 := getVal "x22", X23 := getVal "x23",
    X24 := getVal "x24", X25 := getVal "x25", X26 := getVal "x26", X27 := getVal "x27",
    X28 := getVal "x28", X29 := getVal "x29", X30 := getVal "x30", SP := getVal "sp" stackLocation
  }

def modifierName : SymModifier → String
  | .gotEntry .got => "got" | .gotEntry .gottprel => "gottprel" | .gotEntry .tlsdesc => "tlsdesc"
  | .tprel => "tprel"

def parseModifier? : String → Option SymModifier
  | "got" => some (.gotEntry .got) | "gottprel" => some (.gotEntry .gottprel)
  | "tlsdesc" => some (.gotEntry .tlsdesc) | "tprel" => some .tprel | _ => none

/-- A decimal or `0x` hexadecimal integer, optionally negative, in the `Int64` range. -/
def parseInt64? (s : String) : Option Int64 := do
  let (neg, digits) := match s.toList with
    | '-' :: ds => (true, ds)
    | ds => (false, ds)
  let n ← match digits with
    | '0' :: 'x' :: hex@(_ :: _) => hex.foldlM (init := 0) fun n c => (16 * n + ·) <$> hexDigit? c
    | dec => (String.ofList dec).toNat?
  let i : Int := if neg then -n else n
  if -2 ^ 63 ≤ i && i < 2 ^ 63 then some (.ofInt i) else none
where
  hexDigit? (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
    else none

/-- The symbol values that a test supplies for the linker, one per line
    `# Resolved: <modifier> <symbol> = <value>` (e.g. `# Resolved: tprel tv = 0x1240`), where
    `<modifier>` is `got`, `gottprel`, `tlsdesc` or `tprel` and `<value>` is read by `parseInt64?`.
    Tokens are separated by whitespace (so indentation and a CRLF line ending are allowed). A
    malformed line, or a second line for the same modifier and symbol, is an error. -/
def parseResolved (asmCode : String) : Except String (List ((SymModifier × Label) × Int64)) := do
  let mut resolved := []
  for line in asmCode.splitOn "\n" do
    let some rest := line.trimAsciiStart.toString.dropPrefix? "# Resolved:" | continue
    let entry? := match rest.toString.splitToList Char.isWhitespace |>.filter (· ≠ "") with
      | [m, l, "=", v] => (fun m v => ((m, l), v)) <$> parseModifier? m <*> parseInt64? v
      | _ => none
    let some entry := entry? | throw s!"invalid `# Resolved:` line: {line.trimAsciiEnd}"
    if resolved.any (·.1 == entry.1) then
      throw s!"second `# Resolved:` line for {modifierName entry.1.1} {entry.1.2}"
    resolved := resolved ++ [entry]
  return resolved

/-- Check that the test supplies a value for each symbol that `prog` uses, and only for those. -/
def checkResolved (prog : Program) (resolved : List ((SymModifier × Label) × Int64)) :
    Except String Unit := do
  for (m, l) in prog.usedSymbols do
    unless resolved.any (·.1 == (m, l)) do throw s!"missing `# Resolved: {modifierName m} {l} = ...`"
  for ((m, l), _) in resolved do
    unless prog.usedSymbols.contains (m, l) do throw s!"unused `# Resolved:` line for {modifierName m} {l}"

#guard (parseResolved "# Resolved: tprel tv = 4672\nmrs x1, tpidr_el0").toOption == some [((.tprel, "tv"), 4672)]
#guard (parseResolved "# Resolved:\tgot  foo =\t0x1008\r\n").toOption == some [((.gotEntry .got, "foo"), 0x1008)]
#guard (parseResolved "# Resolved: tprel tv = -16").toOption == some [((.tprel, "tv"), -16)]
#guard (parseResolved "# Resolved: tprel tv = 9223372036854775807").toOption == some [((.tprel, "tv"), 0x7fffffffffffffff)]
#guard (parseResolved "# Resolved: tprel tv = -9223372036854775808").toOption == some [((.tprel, "tv"), -0x8000000000000000)]
#guard parseResolved "# Resolved: tprel tv = 9223372036854775808" matches .error _
#guard parseResolved "# Resolved: tprel tv = 18446744073709551617" matches .error _
#guard parseResolved "# Resolved: tprel tv = 0x" matches .error _
#guard parseResolved "# Resolved: tprel tv = 12abc" matches .error _
#guard parseResolved "# Resolved: tprel tv 4672" matches .error _
#guard parseResolved "# Resolved: tprel_hi12 tv = 4672" matches .error _
#guard parseResolved "# Resolved: tprel tv = 1\n# Resolved: tprel tv = 1" matches .error _
#guard parseResolved "# Resolved: tprel tv = 1\n  # Resolved: tprel tv = 1" matches .error _
#guard parseResolved " \t# Resolved: tprel tv = nonsense\nnop" matches .error _
#guard (parseResolved "\t# Resolved: tprel tv = 1").toOption == some [((.tprel, "tv"), 1)]
#guard parseResolved "# Resolved: tprel tv = 1\n# Resolved: gottprel tv = 1" matches .ok [_, _]
#guard checkResolved ⸨prog| add x0, x1, :tprel_lo12_nc:tv ⸩ [] matches .error _
#guard checkResolved ⸨prog| add x0, x1, :tprel_lo12_nc:tv ⸩ [((.tprel, "tv"), 1)] matches .ok ()
#guard checkResolved ⸨prog| add x0, x1, :tprel_lo12_nc:tv ⸩ [((.tprel, "tv"), 1), ((.tprel, "tw"), 1)]
  matches .error _

/-- Whether `i`'s outcome may depend on where the code is, as it reads the PC: `adr` and `adrp`, `bl` and
`blr`, which write it to `x30`, and any instruction whose operands hold a label, a literal's address or
the address of an instruction (`.`), other than a branch target: a branch within the code goes to the
same instruction wherever the code is. -/
def Kraken.AArch64.Instr.readsPC (i : Instr) : Bool :=
  match i with
  | ⟨_, .ADR ..⟩ | ⟨_, .ADRP ..⟩ | ⟨_, .BL _⟩ | ⟨_, .BLR _⟩ => true
  | ⟨_, .B _⟩ | ⟨_, .B_cond ..⟩ | ⟨_, .CBZ ..⟩ | ⟨_, .CBNZ ..⟩ | ⟨_, .TBZ ..⟩ | ⟨_, .TBNZ ..⟩ => false
  | ⟨_, op⟩ => (toExpr op).getUsedConstants.any [``ConstExpr.label, ``ConstExpr.before_current_instruction,
      ``ConstExpr.after_current_instruction, ``LitAddrExpr.mk].contains

/-- The start of the error of a program with an instruction that reads the PC (`Instr.readsPC`). -/
def readsPCError : String := "An instruction that reads the PC is not predicted"

/-- Fails, with `readsPCError`, if an instruction of `prog` reads the PC (`Instr.readsPC`): its outcome on
Kraken's layout, `Program.fakeLayout`, is not the hardware's, which Kraken's are compared with. -/
def checkLayout (prog : Program) : IO Unit := do
  if let some (.instr i) := prog.find? fun | .instr i => i.readsPC | _ => false then
    throw (.userError s!"{readsPCError} (Kraken's layout is not the hardware's): {Print.instr i}")

/-- The labels that the expression `e` refers to: those of `ConstExpr.label` and `LitAddrExpr`. -/
partial def labelRefs : Expr → List String
  | .app (.const c _) (.lit (.strVal l)) => if c == ``ConstExpr.label || c == ``LitAddrExpr.mk then [l] else []
  | .app f a => labelRefs f ++ labelRefs a
  | _ => []

/-- The start of the error of a program that refers to a label it does not define (`checkLabels`). -/
def undefinedLabelError : String := "A reference to a label that the program does not define is not predicted"

/-- Fails, with `undefinedLabelError`, if an instruction of `prog` refers to a label that `prog` does not
define: such as `_end`, which the hardware binary's linker defines at the end of its data. -/
def checkLabels (prog : Program) : IO Unit := do
  let defined := prog.filterMap fun | .label l => some l | _ => none
  for d in prog do
    if let .instr i := d then
      if let some l := (labelRefs (toExpr i.operation)).find? (!defined.contains ·) then
        throw (.userError s!"{undefinedLabelError}: {l}")

/-- The program of `asmCode`, with no instruction that reads the PC (`checkLayout`) and no reference to a
label it does not define (`checkLabels`), its initial state with registers `initRegs` at its first
instruction, and its stopping condition, reaching the address after its last. Those come from the
layout, not from labels, which the program could define itself. The values that the linker supplies for
relocation operators are the test's `# Resolved:` lines (`parseResolved`). -/
def parseProgram (asmCode : String) (initRegs : Reg64s) :
    IO (Executable × SymbolResolver × MachineState × (MachineState → Bool)) := do
  let prog ← Kraken.AArch64.Parser.parse (Kraken.Parser.stripDirectives asmCode)
  checkLayout prog
  checkLabels prog
  let resolved ← IO.ofExcept (parseResolved asmCode)
  IO.ofExcept (checkResolved prog resolved)
  let exe := Program.fakeLayout prog
  let endPc := exe.addrOf exe.program.length
  return (exe, { symbol? m l := resolved.lookup (m, l) },
    ⟨{regs := initRegs, dmem := initStack stackLocation}, exe.startAddr⟩, fun s => s.pc == endPc)

/-- The error `e` of a run from `start` that ended at the instruction at `pc`. An UNDEFINED instruction's
names its offset from `start`, for the harness to compare with the PC of the hardware's SIGILL, as it
compares the address that a Data Abort's error names with its SIGBUS. -/
def located (start pc : Int64) (e : String) : String :=
  if e == Kraken.Effects.invalidOpcodeError then s!"{e} at offset {(pc - start).toInt}" else e

/-- `Executable.eval` from `s`, in a run from `start`, with its error `located`. -/
partial def evalLocated [PACFunction] [SymbolResolver] (exe : Executable) (start : Int64) (s : MachineState) (until_ : MachineState → Bool) :
    Except String MachineState :=
  if until_ s then .ok s else
    match (Executable.step exe s .done).run (hash s.1.regs) with
    | .ok s' => evalLocated exe start s' until_
    | .error e => .error (located start s.pc e)

def runKraken (asmCode : String) (initRegs : Reg64s := initData.regs)
    : IO (Except String MachineState) := do
  try
    let (exe, resolver, init, until_) ← parseProgram asmCode initRegs
    let := resolver
    -- The initial state has no FEAT_PAuth (`pauth = none`), so no PAC is ever computed.
    let := PACFunction.unimplemented
    return evalLocated exe init.pc init until_
  catch e =>
    return .error e.toString

/-- The start of the error of an access outside the stack mapping (`outsideStack`). -/
def outsideStackError : String := "Access outside the stack mapping"

/-- The error of an access outside the stack mapping, the only memory the hardware harness maps, or
`none` for one inside it. -/
def outsideStack (p : Std.Rco Kraken.AddressBound) : Option String :=
  if (stackLocation - stackSize.toUInt64).toNat ≤ p.lower.val ∧ p.upper.val ≤ stackLocation.toNat then none
  else some s!"{outsideStackError} at {p.lower.val}"

/-- The results of `Effects.run`, with an access outside the stack mapping an error, one for each
resolution of the labelled outcomes and the choices of a `Bool`, with the other choices resolved by
`h`. An access outside the stack mapping is an error even when nothing is then loaded or stored. -/
def resolutions (h : UInt64) : Effects → List (Except String MachineState)
  | .require_read_access p ok | .require_write_access p ok =>
    match outsideStack p with
    | some e => [.error e]
    | none => resolutions h (ok ())
  | .require_exec_access _ ok => resolutions h (ok ())
  | @Kraken.Effects.undefined _ _ t cont =>
    if t.enumerated then resolutions h (cont (t.from_hash 0)) ++ resolutions h (cont (t.from_hash (-1)))
    else resolutions h (cont (t.from_hash h))
  | .exclusive_pass cont => resolutions h (cont false) ++ resolutions h (cont true)
  | e => [e.run h]

/-- How a run resolves its choices: the outcomes of its labelled store-exclusives (`exclusive_pass`) and
of its choices of a `Bool` (`undefined` of an `enumerated` type), each in order, and the hash that
resolves its other choices, its UNKNOWN values. -/
structure Resolution where
  labelled : List Bool
  branches : List Bool
  unknown : UInt64

/-- The error of a choice of a `Bool` reached with no branch left (`Resolution.run`). -/
def noBranchLeft : String := "No branch left for a choice"

/-- `Effects.run`, with an access outside the stack mapping an error, resolving the choices by `r`: the final state, what is left of `r`, and the spans
read, as `[lower, upper)`. -/
def Resolution.run (r : Resolution) (reads : List (Nat × Nat)) :
    Effects → Except String (MachineState × Resolution × List (Nat × Nat))
  | .exclusive_pass k => match r.labelled with
    | b :: bs => Resolution.run { r with labelled := bs } reads (k b)
    | [] => .error Kraken.Effects.noOutcomeLeft
  | @Kraken.Effects.undefined _ _ inst k =>
    if inst.enumerated then match r.branches with
      | b :: bs => Resolution.run { r with branches := bs } reads (k (inst.from_hash (if b then -1 else 0)))
      | [] => .error noBranchLeft
    else Resolution.run r reads (k (inst.from_hash r.unknown))
  | .require_read_access p ok => match outsideStack p with
    | some e => .error e
    | none => Resolution.run r ((p.lower.val, p.upper.val) :: reads) (ok ())
  | .require_write_access p ok => match outsideStack p with
    | some e => .error e
    | none => Resolution.run r reads (ok ())
  | .require_exec_access _ ok => Resolution.run r reads (ok ())
  | e => (e.run 0).map (·, r, reads)

/-- The error of a run in which an instruction may read an UNKNOWN value. -/
def readsUnknown : String := "The outcome depends on an UNKNOWN value"

/-- The general-purpose registers that the expression `e` holds, by number: each `XReg`, and `sp` and
`xzr` as 31. Labels, which are strings, hold none. -/
def heldRegs (e : Expr) : List Nat :=
  e.getUsedConstants.toList.filterMap fun c =>
    if c == ``XRegOrSp.SP || c == ``XRegOrXzr.XZR then some 31
    else if c.getPrefix == ``XReg then (c.getString!.drop 1).toString.toNat? else none

open Elab Term in
/-- `op`, an `Operation`, with each register it only writes replaced by `zr _` in a `RegOrZr` and by
`sp _` in a `RegOrSp`. Those are its fields named `dst`, `dst1`, `dst2` and `status`, except in `bfm` and
`movk`, which also read `dst`. -/
elab "replace_dsts% " zr:term:max sp:term:max op:term:max : term <= ty => do
  let alts ← (← getConstInfoInduct ``Operation).ctors.toArray.mapM fun c => do
    let fields ← Meta.forallTelescope (← getConstInfoCtor c).type fun xs _ => xs.mapM fun x => do
      let d ← x.fvarId!.getDecl
      return (d.userName, d.type.getAppFn.constName?)
    let vars : Array Term := fields.mapIdx fun i _ => mkIdent (.mkSimple s!"x{i}")
    let args ← (fields.zip vars).mapM fun ((n, ty), v) =>
      if c == ``Operation.BFM || c == ``Operation.MOVK || ![`dst, `dst1, `dst2, `status].contains n then pure v
      else if ty == some ``RegOrZr then `($zr _)
      else if ty == some ``RegOrSp then `($sp _)
      else pure v
    `(Lean.Parser.Term.matchAltExpr| | @$(mkIdent c):ident $vars* => @$(mkIdent c):ident $args*)
  elabTerm (← `(match $op:term with $alts:matchAlt*)) ty

/-- `op` with each register it only writes replaced by `zr _` or `sp _` (`replace_dsts%`). -/
def Kraken.AArch64.Operation.replaceDsts (zr : ∀ w, RegOrZr w) (sp : ∀ w, RegOrSp w) {w} (op : Operation w) : Operation w :=
  replace_dsts% zr sp op

/-- The general-purpose registers `i` reads, by number (31 for `sp`): those its operands hold, other than
those it only writes, and the implicit ones, `x30` and `sp` of the pointer authentication of `x30`. The
registers its operands hold that it only writes are those they hold with them replaced by `xzr` and `sp`,
but not with them replaced by `x0`. -/
def Kraken.AArch64.Instr.reads (i : Instr) : List Nat :=
  let held (zr : ∀ w, RegOrZr w) (sp : ∀ w, RegOrSp w) := heldRegs (toExpr (i.operation.replaceDsts zr sp))
  let implicit := match i with
    | ⟨_, .RETA _⟩ | ⟨_, .PACISP _⟩ | ⟨_, .AUTISP _⟩ => [30, 31]
    | _ => []
  (held (.low .XZR) (.low .SP)).filter (held (.low (.reg .X0)) (.low (.reg .X0))).contains ++ implicit

/-- Where `lo` and `hi` differ: the registers, by number (31 for `sp`), the stack bytes, by address, and
whether the flags do. -/
def differing (lo hi : MachineData) : List Nat × List Nat × Bool :=
  let (l, h) := (summarize lo, summarize hi)
  let regs := (List.range 32).filter fun i => (l.regs[i]?.map (·.2)) != (h.regs[i]?.map (·.2))
  let base := (stackLocation - stackSize.toUInt64).toNat
  let bytes := (List.range stackSize).filterMap fun i => if l.mem[i]? != h.mem[i]? then some (base + i) else none
  (regs, bytes, l.flags != h.flags)

/-- The most instructions `runPair` runs on one path. -/
def maxSteps : Nat := 1000

/-- `Executable.eval` from `init`, twice in step, resolving the choices by `labelled` and `branches`, and
the UNKNOWN values to all zeros (`lo`) and to all ones (`hi`). Where the two states differ, they hold
UNKNOWN values. So it is an error, `readsUnknown`, for an instruction to read a register that differs,
to read a byte that differs, or to run while the flags differ, and for the two runs to go different
ways: Kraken's outcomes are only those in which no instruction reads an UNKNOWN value. -/
def runPair [PACFunction] [SymbolResolver] (exe : Executable) (labelled branches : List Bool) (init : MachineState)
    (until_ : MachineState → Bool) : Except String (MachineState × MachineState) := do
  let mut (lo, hi) := (init, init)
  let mut (rlo, rhi) : Resolution × Resolution := (⟨labelled, branches, 0⟩, ⟨labelled, branches, -1⟩)
  for _ in [0 : maxSteps] do
    if lo.pc != hi.pc then throw readsUnknown
    if until_ lo then return (lo, hi)
    let (regs, bytes, flags) := if lo.data == hi.data then ([], [], false) else differing lo.data hi.data
    let reads := (exe.directivesAtAddress lo.pc).flatMap fun d => match d.directive with
      | Kraken.Directive.instr i => i.reads
      | _ => []
    if flags || reads.any regs.contains then throw readsUnknown
    match rlo.run [] (Executable.step exe lo .done), rhi.run [] (Executable.step exe hi .done) with
    | .ok (lo', rlo', reads), .ok (hi', rhi', _) =>
      if reads.any fun (a, b) => bytes.any fun x => a ≤ x ∧ x < b then throw readsUnknown
      (lo, hi, rlo, rhi) := (lo', hi', rlo', rhi')
    | .error e, .error e' => throw (if e == e' then located init.pc lo.pc e else readsUnknown)
    | _, _ => throw readsUnknown
  throw s!"more than {maxSteps} instructions in a run"

/-- The outcomes of a run that may make choices: its final states, each with its UNKNOWN values resolved
to all zeros and to all ones, its errors (faults among them), and whether a store-exclusive in it reached
its labelled outcome. -/
structure Outcomes where
  states : Array (MachineData × MachineData)
  errors : Array String
  labelled : Bool

/-- The most labelled outcomes and choices of a `Bool` that `runOutcomes` follows in one run. -/
def maxChoices : Nat := 12

/-- Every outcome of `exe` from `init` to `until_`: one for every resolution of its labelled outcomes and
of its choices of a `Bool`, found by extending a resolution whenever a run needs one more, with its
UNKNOWN values resolved to all zeros and to all ones (`runPair`). Since no instruction reads an UNKNOWN
value, the two differ in exactly the bits UNKNOWN values decide, and those bits may take any value. A run
in which an instruction may read one is an error of the whole, as is one with too many choices, one with
an exclusive outside memory or through a tagged pointer, which Kraken does not model
(`exclusiveOutsideMemory`, `exclusiveTagged`), and one with an access outside the stack mapping: that is a
rule of the harness, which maps only the stack, not of the model. -/
def runOutcomes [PACFunction] [SymbolResolver] (exe : Executable) (init : MachineState) (until_ : MachineState → Bool) : Except String Outcomes := do
  let mut found : Outcomes := ⟨#[], #[], false⟩
  let mut todo : List (List Bool × List Bool) := [([], [])]
  repeat
    let (labelled, branches) :: rest := todo | break
    todo := rest
    -- A resolution with a labelled outcome exists because a run reached a labelled store-exclusive.
    unless labelled.isEmpty do found := { found with labelled := true }
    let extend := fun (more : Bool → List Bool × List Bool) => do
      if labelled.length + branches.length ≥ maxChoices then
        throw s!"more than {maxChoices} labelled outcomes and choices of a Bool in a run"
      return [more false, more true] ++ rest
    match runPair exe labelled branches init until_ with
    | .ok (lo, hi) =>
      unless found.states.contains (lo.data, hi.data) do
        found := { found with states := found.states.push (lo.data, hi.data) }
    | .error e =>
      if e == Kraken.Effects.noOutcomeLeft then todo ← extend (labelled ++ [·], branches)
      else if e == noBranchLeft then todo ← extend (labelled, branches ++ [·])
      else if e == readsUnknown || e.startsWith "more than" || e.startsWith outsideStackError ||
        e == exclusiveOutsideMemoryError || e == exclusiveTaggedError then throw e
      else unless found.errors.contains e do found := { found with errors := found.errors.push e }
  return found

/-! ## Fuzzer instantiation -/

/-- The four status flag values as bits, in the layout of `NondetSupportingType.from_hash`
(n, z, c, v = bits 0..3). -/
instance : StatusFlagBits StatusFlags where
  numBits := 4
  toBits f := f.n.toNat ||| f.z.toNat <<< 1 ||| f.c.toNat <<< 2 ||| f.v.toNat <<< 3
  ofBits := Kraken.NondetSupportingType.from_hash

instance {w} : CoeOut (Operation w) Instr := ⟨(⟨w, ·⟩)⟩

instance : Gen RegWidth := ⟨gen_ctors% RegWidth⟩
instance : Gen XReg := ⟨gen_ctors% XReg⟩
instance : Gen XRegOrSp := ⟨gen_ctors% XRegOrSp⟩
instance : Gen XRegOrXzr := ⟨gen_ctors% XRegOrXzr⟩
instance {w} : Gen (RegOrSp w) := ⟨(.low · w) <$> gen⟩
instance {w} : Gen (RegOrZr w) := ⟨(.low · w) <$> gen⟩
instance : Gen RegOrSpW := ⟨gen_ctors% RegOrSpW⟩
instance : Gen RegOrZrW := ⟨gen_ctors% RegOrZrW⟩
instance : Gen ExtendType := ⟨gen_ctors% ExtendType⟩
instance : Gen MemExtendType := ⟨gen_ctors% MemExtendType⟩
instance : Gen ExtendAmount := ⟨gen_ctors% ExtendAmount⟩
instance : Gen MemExtendAmount := ⟨gen_ctors% MemExtendAmount⟩
instance : Gen ShiftType := ⟨gen_ctors% ShiftType⟩
instance : Gen ImmShift := ⟨gen_ctors% ImmShift⟩
instance {w} : Gen (MovShift w) where gen := match w with
  | .W32 => pick #[.LSL0, .LSL16] | .W64 => pick #[.LSL0, .LSL16, .LSL32, .LSL48]
instance : Gen Index := ⟨gen_ctors% Index⟩
instance : Gen Extend := ⟨gen_ctors% Extend⟩
instance : Gen MemExtend := ⟨gen_ctors% MemExtend⟩
instance : Gen ExtRegExpr := ⟨gen_ctors% ExtRegExpr⟩
instance : Gen MemExtRegExpr := ⟨gen_ctors% MemExtRegExpr⟩
instance : Gen CondCode := ⟨gen_ctors% CondCode⟩
instance : Gen PrefetchOp := ⟨gen_ctors% PrefetchOp⟩
instance : Gen BarrierOp := ⟨gen_ctors% BarrierOp⟩
instance : Gen AtomicOp := ⟨gen_ctors% AtomicOp⟩
instance : Gen AtomicOrder := ⟨gen_ctors% AtomicOrder⟩
instance : Gen SysReg := ⟨gen_ctors% SysReg⟩
instance : Gen PACKey := ⟨gen_ctors% PACKey⟩
instance : Gen BTITargets := ⟨gen_ctors% BTITargets⟩

-- Bit positions, bitfield bounds and condition flags are in 0..63.
instance : Gen Nat := ⟨oneOf #[nextNat 16, nextNat 32, nextNat 64]⟩
instance : Gen Int64 := ⟨genInt64 #[3, 6, 8, 12, 16, 32, 64]⟩
instance : Gen (BitVec 16) := ⟨BitVec.ofNat 16 <$> nextNat 65536⟩
instance : Gen ConstExpr := ⟨.int64 <$> gen⟩

instance : Gen ImmExpr := ⟨gen_ctors% ImmExpr⟩
instance {w} : Gen (ShiftRegExpr w) := ⟨gen_ctors% ShiftRegExpr⟩
instance : Gen ImmAddrExpr := ⟨gen_ctors% ImmAddrExpr⟩
instance : Gen AddrOff := ⟨gen_ctors% AddrOff⟩
-- Half of all addresses are slots near sp in Kraken's stack mapping [sp - 800, sp).
instance : Gen AddrExpr := ⟨oneOf #[gen_ctors% AddrExpr, do
  let off : Int := (← pick #[-16, -8, -4, -2, -1, 4, 8, 16]) * (← nextNat 16)
  return { base := .SP, off := .imm { imm := .int64 (.ofInt off), index := ← gen } }]⟩
instance : Gen UnscaledAddrExpr := ⟨oneOf #[gen_ctors% UnscaledAddrExpr,
  return { base := .SP, imm := .int64 (.ofInt ((← nextNat 512) - 256)) }]⟩
instance : Gen BaseAddrExpr := ⟨oneOf #[gen_ctors% BaseAddrExpr, return { base := .SP }]⟩
instance : Gen LitAddrExpr := ⟨gen_ctors% LitAddrExpr⟩
instance : Gen LitPoolExpr := ⟨gen_ctors% LitPoolExpr⟩
instance : Gen GotEntry := ⟨gen_ctors% GotEntry⟩
instance : Gen Kraken.AArch64.Literal := ⟨gen_ctors% Kraken.AArch64.Literal⟩
instance : Gen AddrOrLit := ⟨gen_ctors% AddrOrLit⟩
instance : Gen ExtOrImmReg := ⟨gen_ctors% ExtOrImmReg⟩
/-- An even-odd register pair `R(2n)`, `R(2n+1)`, as `casp` takes (the last is `x30`, `xzr`). -/
def genPair (w : RegWidth) : GenM (RegOrZr w × RegOrZr w) := do
  let (r1, r2) : XRegOrXzr × XRegOrXzr ← pick #[(.reg .X0, .reg .X1), (.reg .X2, .reg .X3),
    (.reg .X4, .reg .X5), (.reg .X6, .reg .X7), (.reg .X8, .reg .X9), (.reg .X10, .reg .X11),
    (.reg .X12, .reg .X13), (.reg .X14, .reg .X15), (.reg .X16, .reg .X17), (.reg .X18, .reg .X19),
    (.reg .X20, .reg .X21), (.reg .X22, .reg .X23), (.reg .X24, .reg .X25), (.reg .X26, .reg .X27),
    (.reg .X28, .reg .X29), (.reg .X30, .XZR)]
  return (.low r1 w, .low r2 w)

-- Independently drawn registers almost never form the pairs of `casp`, so it draws pairs.
instance : Gen Instr := ⟨do
  match ← (gen_ctors% Operation : GenM Instr) with
  | ⟨w, .CASP order _ _ _ _ addr⟩ =>
    let (cmp1, cmp2) ← genPair w
    let (new1, new2) ← genPair w
    return ⟨w, .CASP order cmp1 cmp2 new1 new2 addr⟩
  | i => return i⟩

def runAssembler (path : System.FilePath) : IO IO.Process.Output := do
  let searchPath := ((← IO.getEnv "PATH").getD "").splitOn ":"
  -- As `asm_tests.py`'s `MARCH`.
  let march := "-march=armv8-a+rcpc+lse"
  for (cmd, args) in #[
    ("aarch64-linux-gnu-as", #[march]),
    ("aarch64-none-elf-as", #[march]),
    ("clang", #["--target=aarch64-linux-gnu", march, "-c", "-x", "assembler", "-ferror-limit=0"]),
    ("clang-19", #["--target=aarch64-linux-gnu", march, "-c", "-x", "assembler", "-ferror-limit=0"]),
    ("clang-18", #["--target=aarch64-linux-gnu", march, "-c", "-x", "assembler", "-ferror-limit=0"]),
    ("clang-17", #["--target=aarch64-linux-gnu", march, "-c", "-x", "assembler", "-ferror-limit=0"]),
    ("clang-16", #["--target=aarch64-linux-gnu", march, "-c", "-x", "assembler", "-ferror-limit=0"])
  ] do
    if ← searchPath.anyM fun dir => (System.FilePath.mk dir / cmd).pathExists then
      return ← IO.Process.output { cmd, args := args ++ #["-o", "/dev/null", path.toString] }
  throw (.userError "no AArch64 assembler found")

/-- The register numbered `i` as in `Instr.reads`. -/
def regNumbered (i : Nat) : XRegOrSp := if i < 31 then .reg (XReg.ofNat i) else .SP

/-- The base, size and whether it is of a pair of a store-exclusive `i`'s access; `none` for other
instructions. -/
def storeExclusive? : Instr → Option (BaseAddrExpr × Nat × Bool)
  | ⟨w, .STXR _ _ m⟩ | ⟨w, .STLXR _ _ m⟩ => some (m, w.bytes, false)
  | ⟨_, .STXRB _ _ m⟩ | ⟨_, .STLXRB _ _ m⟩ => some (m, 1, false)
  | ⟨_, .STXRH _ _ m⟩ | ⟨_, .STLXRH _ _ m⟩ => some (m, 2, false)
  | ⟨w, .STXP _ _ _ m⟩ | ⟨w, .STLXP _ _ _ m⟩ => some (m, w.pair.bytes, true)
  | _ => none

/-- The step of the generated instruction `i` from `s`, at address 0, with its choices resolved by `h` and
its labelled outcome `out`. -/
def stepInstr (i : Instr) (s : MachineData) (h : UInt64) (out : Bool) : Except String MachineState :=
  letI : Kraken.Labels := ⟨fun _ => none⟩
  letI := PACFunction.unimplemented
  -- The generated instructions use no relocation operators.
  letI := SymbolResolver.empty
  ((Directive.interp (.instr i) s ⟨0, 4⟩ (fun s => .done ⟨s, 4⟩) (fun a s => .done ⟨s, a⟩)).runWith h [out]).map (·.1)

/-- A random instruction and a random state to step it from (`checkReads`). -/
def genReadsCase : GenM (Instr × MachineData) := do
  let i : Instr ← gen
  let regs ← (List.range 31).foldlM (init := initData.regs) fun regs r => do
    return regs.setXReg (XReg.ofNat r) (← genInt64 #[8, 16, 32, 64]).toUInt64.toBitVec
  let sp := stackLocation - 16 * (← nextNat 25).toUInt64
  let s := { initData with regs := { regs with SP := sp }, status := StatusFlagBits.ofBits (← nextNat 16).toUInt64 }
  let marked ← pick #[false, true]
  return (i, match storeExclusive? i with
    | some (m, bytes, pair) =>
      if marked then
        let addr := (stackLocation - 64).toBitVec
        { s with regs := s.regs.setRegOrSp m.base addr, excl := .exclusiveAccess ⟨addr, bytes, pair, m.tagChecked⟩ }
      else s
    | none => s)

/-- Checks `Instr.reads` against the semantics, on `count` random instructions from random states, from
`seed`: setting a register an instruction does not read to another value changes nothing in the outcome
of its step, with its choices resolved to all zeros and to all ones and its labelled outcome either way,
but that register, where the instruction does not write it. Half the store-exclusives find the monitor
marked by a matching load-exclusive at an aligned slot of the stack mapping, so that they may store. Only the instructions that assemble are checked, as only those are fuzzed.
The number checked, and those for which that fails, with what they read. -/
def checkReads (seed count : Nat) : IO (Nat × List String) := do
  -- A draw fails where an operand has no generator, as a label.
  let draws := ((List.range count).foldl (init := ([], mkStdGen seed)) fun (acc, g) _ =>
    let (x, g) := genReadsCase.run.run g
    (x.toList ++ acc, g)).1
  let assembled ← filterAssemblable runAssembler (draws.map (Print.instr ·.1)).toArray
  let draws := draws.filter (assembled.contains <| Print.instr ·.1)
  return (draws.length, draws.filterMap fun (i, s) =>
    let ok := (List.range 32).all fun r =>
      i.reads.contains r ||
      let reg := regNumbered r
      let v := ~~~(s.regs.getRegOrSp64 reg)
      [(0, false), (0, true), (-1, false), (-1, true)].all fun (h, out) =>
        match stepInstr i s h out, stepInstr i { s with regs := s.regs.setRegOrSp64 reg v } h out with
        | .ok a, .ok b =>
          a.pc == b.pc && { b.data with regs := b.data.regs.setRegOrSp64 reg (a.data.regs.getRegOrSp64 reg) } == a.data &&
          (b.data.regs.getRegOrSp64 reg == a.data.regs.getRegOrSp64 reg || b.data.regs.getRegOrSp64 reg == v)
        | .error e, .error e' => e == e'
        | _, _ => false
    if ok then none else some s!"{Print.instr i}: reads {i.reads}")

-- Loads a random 64-bit value into a general-purpose register.
def genSeed : GenM String := do
  let r := Kraken.AArch64.Print.xreg .W64 (← gen)
  let ldr := s!"ldr {r}, ={← nextNat (2 ^ 64)}"
  if ← pick #[true, false] then return ldr
  -- Also push it onto the stack, moving sp into the mapped stack region so positive-offset
  -- and post-indexed [sp, ...] accesses are in bounds and see non-0xff data.
  return s!"{ldr}\nstr {r}, [sp, #-16]!"

/-- A load-exclusive and then a store-exclusive, on a 16-byte aligned slot of the stack mapping. With
`exact`, and otherwise two in five, they match the load-exclusive's address, size and number of
registers, so the store-exclusive reaches its labelled outcome. The others are any store-exclusive
at its address, one of its size and another number of registers there where there is one, or any
aligned store-exclusive up to 64 bytes above. The registers are distinct, so no register constraint is
unpredictable. A pair with another number of registers may end in a Data Abort, so the harness runs it
alone (`FuzzConfig.predict`). -/
def genChoice (exact : Bool) : GenM String := do
  let mut free := (List.range 29).toArray
  let mut regs := #[]
  for _ in [0 : 7] do
    let r ← pick free
    free := free.erase r
    regs := regs.push r
  let (b, c, s, t, t2, u, u2) := (regs[0]!, regs[1]!, regs[2]!, regs[3]!, regs[4]!, regs[5]!, regs[6]!)
  -- (mnemonic stem, bytes, transfer register width, a pair?)
  let kinds := #[("xrb", 1, "w", false), ("xrh", 2, "w", false), ("xr", 4, "w", false),
    ("xr", 8, "x", false), ("xp", 8, "w", true), ("xp", 16, "x", true)]
  let lkind ← pick kinds
  -- The same size with another number of registers, if any (8 bytes: `ldxr x` and `ldxp w`).
  let otherCount := kinds.filter fun k => k.2.1 == lkind.2.1 && k.2.2.2 != lkind.2.2.2
  let ((sstem, _, sw, spair), off) ← if exact then pure (lkind, 0) else oneOf <|
    #[pure (lkind, 0), pure (lkind, 0), return (← pick kinds, 0)] ++
    (if otherCount.isEmpty then #[] else #[return (← pick otherCount, 0)]) ++
    #[do let k ← pick kinds; return (k, k.2.1 * (1 + (← nextNat 4)))]
  let (lstem, _, lw, lpair) := lkind
  let load := s!"{← pick #["ld", "lda"]}{lstem} {lw}{t}, " ++ (if lpair then s!"{lw}{t2}, " else "") ++ s!"[x{b}]"
  let store := s!"{← pick #["st", "stl"]}{sstem} w{s}, {sw}{u}, " ++ (if spair then s!"{sw}{u2}, " else "") ++
    (if off == 0 then s!"[x{b}]" else s!"[x{c}]")
  -- Below the at most 64 bytes that `genSeed` pushes, with room for `off` and the access.
  let addr := s!"sub x{b}, sp, #{16 * (6 + (← nextNat 39))}"
  return "\n".intercalate ([addr] ++ (if off == 0 then [] else [s!"add x{c}, x{b}, #{off}"]) ++ [load, store])

def fuzzConfig : FuzzConfig MachineData StatusFlags StateSummary where
  initData := initData
  getStatus := (·.status)
  setStatus s status := { s with status }
  parseSteps asmCode := do
    let .ok prog ← (Kraken.AArch64.Parser.parse asmCode).toBaseIO | failure
    let .ok () ← (checkLayout prog *> checkLabels prog).toBaseIO | failure
    let exe := Program.fakeLayout prog
    let := exe.labels
    let := PACFunction.unimplemented
    -- The generated instructions use no relocation operators.
    let := SymbolResolver.empty
    return exe.withAddresses.map fun d : Kraken.Addressable Directive =>
      { d with directive := fun s p h =>
          let e := d.directive.interp s p (fun s => .done ⟨s, p.upper⟩) (fun _ _ => .unimplemented "jump")
          -- A step whose resolutions differ is not deterministic, whatever `h`.
          match resolutions h e with
          | r :: rs => if rs.all (·.toOption.map (·.data) == r.toOption.map (·.data)) then
              r.toOption.map fun st => (st.data, e.deterministic, e.reachesExclusivePass h)
            else none
          | [] => none }
  summarize := summarize
  genInstr := Kraken.AArch64.Print.instr <$> gen
  runAssembler := runAssembler
  genSeed := genSeed
  defineAllFlagsInstr := "adds x0, x0, x0"
  genChoice := genChoice
  outcomes asmCode := do
    -- A directive, which `parseProgram` drops, is not the program the hardware runs.
    if (asmCode.splitOn "\n").any Kraken.Parser.isDirective then return none
    let .ok (exe, resolver, init, until_) ← (parseProgram asmCode initData.regs).toBaseIO | return none
    let := resolver
    let := PACFunction.unimplemented
    let .ok o := runOutcomes exe init until_ | return none
    return if o.states.isEmpty then none else some (o.states, o.labelled, o.errors)

public def main (args : List String) : IO UInt32 := do
  if let some code ← fuzzConfig.handleCli? args then return code
  if let ["--check-reads", seed, count] := args then
    let some (seed, count) := (·, ·) <$> seed.toNat? <*> count.toNat? | return 1
    let (checked, problems) ← checkReads seed count
    IO.println s!"checked the registers {checked} instructions read"
    problems.forM IO.eprintln
    return if problems.isEmpty then 0 else 1

  if let ["--lines", path] := args then
    let lines := (← IO.FS.readFile path).splitOn "\n"
    let directives := lines.zipIdx.filterMap fun (line, i) => if Kraken.Parser.isDirective line then some (i + 1) else none
    -- The directives are blanked, not dropped, to keep the lines' numbers.
    let kept := lines.map fun line => if Kraken.Parser.isDirective line then "" else line
    let instrs ← Kraken.AArch64.Parser.instrSpans ("\n".intercalate kept)
    IO.println (Json.mkObj [("directives", toJson directives),
      ("instructions", toJson (instrs.map fun (l, c, e) => [l, c, e]))]).compress
    return 0

  let (allOutcomes, args) := match args with
    | "--outcomes" :: args => (true, args)
    | args => (false, args)
  if args.isEmpty then return (1 : UInt32)

  let asmCode ← IO.FS.readFile args[0]!
  let mut initRegs : Reg64s := initData.regs
  if args.length > 1 then
    let jsonStr ← IO.FS.readFile args[1]!
    match parseInitRegs jsonStr with
    | .ok regs => initRegs := regs
    | .error e =>
        IO.eprintln s!"Failed to parse init json: {e}"
        return (1 : UInt32)

  if allOutcomes then
    let result ← try
        let (exe, resolver, init, until_) ← parseProgram asmCode initRegs
        let := resolver
        let := PACFunction.unimplemented
        pure (runOutcomes exe init until_)
      catch e => pure (.error e.toString)
    match result with
    | .ok o =>
        IO.println (Json.mkObj [
          ("states", toJson (o.states.map fun (lo, hi) => fuzzConfig.stateJson lo hi)),
          ("errors", toJson o.errors),
          ("labelled", toJson o.labelled)]).compress
        return (0 : UInt32)
    | .error e =>
        IO.eprintln s!"Kraken Semantic Error: {e}"
        return (1 : UInt32)

  match ← runKraken asmCode initRegs with
  | .ok {data, ..} =>
      IO.println (toJson (summarize data)).compress
      return (0 : UInt32)
  | .error e =>
      IO.eprintln s!"Kraken Semantic Error: {e}"
      return (1 : UInt32)
