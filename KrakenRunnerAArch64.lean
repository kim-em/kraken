module

/-
KrakenRunnerAArch64 - Run AArch64 assembly instructions through Kraken Semantics and obtain results as json.

Usage: krakenrunner_aarch64 <assembly.S> [init_regs.json]
       krakenrunner_aarch64 --outcomes <assembly.S> [init_regs.json]  (every outcome of a run with choices)
       krakenrunner_aarch64 --generate < request.json         (random sequences that Kraken deems deterministic)
       krakenrunner_aarch64 --batch < sequences.json            (predict final states for a JSON array of sequences)

Arguments:
- assembly.S: Assembly source file
- init_regs.json: Optional JSON file providing initial register values

Output:
- Json formatted Machine state of Kraken after running the assembly; with `--outcomes`, every final state
  (`states`, each with its UNKNOWN values all zeros, and in `alt` all ones), every error (`errors`), and
  whether a store-exclusive reached its labelled outcome (`labelled`).
-/

import Kraken.AArch64.Parser
import Kraken.AArch64.Print
import Kraken.AArch64.Semantics
import Kraken.Fuzzer
meta import Kraken.Fuzzer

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
    mem := readStack stackLocation s.dmem }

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

/-- The program of `asmCode` between the labels `_start` and `_end`, its initial state with registers
`initRegs`, and its stopping condition, reaching `_end`. -/
def parseProgram (asmCode : String) (initRegs : Reg64s) :
    IO (Executable × MachineState × (MachineState → Bool)) := do
  let stripped := Kraken.Parser.stripDirectives (_start ++ ":\n" ++ asmCode ++ "\n" ++ _end ++ ":\n")
  let prog ← Kraken.AArch64.Parser.parse stripped
  let exe := Program.fakeLayout prog
  let some start := exe.labels.label? _start
    | throw (.userError s!"Missing start label {_start}")
  let endPc := exe.labels.label? _end
  return (exe, ⟨{regs := initRegs, dmem := initStack stackLocation}, start⟩, fun s => some s.pc == endPc)

def runKraken (asmCode : String) (initRegs : Reg64s := initData.regs)
    : IO (Except String MachineState) := do
  try
    let (exe, init, until_) ← parseProgram asmCode initRegs
    return exe.eval init until_
  catch e =>
    return .error e.toString

/-- The start of the error of an access outside the stack mapping (`outsideStack`). -/
def outsideStackError : String := "Access outside the stack mapping"

/-- The error of an access outside the stack mapping, the only memory the hardware harness maps, or
`none` for one inside it. -/
def outsideStack (p : Std.Rco Kraken.AddressBound) : Option String :=
  if (stackLocation - stackSize.toUInt64).toNat ≤ p.lower.val ∧ p.upper.val ≤ stackLocation.toNat then none
  else some s!"{outsideStackError} at {p.lower.val}"

/-- `Effects.run`, with an access outside the stack mapping an error. That includes a required access
that then loads or stores nothing, as a failing store-exclusive's. -/
def runInStack (h : UInt64) : Effects → Except String MachineState
  | .require_read_access p ok | .require_write_access p ok =>
    match outsideStack p with
    | some e => .error e
    | none => runInStack h (ok ())
  | .require_exec_access _ ok => runInStack h (ok ())
  | @Kraken.Effects.undefined _ _ t cont => runInStack h (cont (t.from_hash h))
  | .exclusive_pass cont => runInStack h (cont (Kraken.NondetSupportingType.from_hash h))
  | e => e.run h

/-- How a run resolves its choices: the outcomes of its labelled store-exclusives (`exclusive_pass`) and
of its choices of a `Bool` (`undefined` of an `enumerated` type), each in order, and the hash that
resolves its other choices, its UNKNOWN values. -/
structure Resolution where
  labelled : List Bool
  branches : List Bool
  unknown : UInt64

/-- The error of a choice of a `Bool` reached with no branch left (`Resolution.run`). -/
def noBranchLeft : String := "No branch left for a choice"

/-- `runInStack`, resolving the choices by `r`: the final state, what is left of `r`, and the spans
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

/-- The general-purpose registers that `text` names, `x<n>` or `w<n>`, by number. -/
def namedRegs (text : String) : List Nat :=
  (text.split (fun c => !c.isAlphanum)).toList.filterMap fun tok =>
    let tok := tok.toString
    if tok.startsWith "x" || tok.startsWith "w" then (tok.drop 1).toString.toNat? else none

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
UNKNOWN values. So it is an error, `readsUnknown`, for an instruction to name a register that differs,
to read a byte that differs, or to run while the flags differ, and for the two runs to go different
ways: Kraken's outcomes are only those in which no instruction reads an UNKNOWN value. -/
def runPair (exe : Executable) (labelled branches : List Bool) (init : MachineState)
    (until_ : MachineState → Bool) : Except String (MachineState × MachineState) := do
  let mut (lo, hi) := (init, init)
  let mut (rlo, rhi) : Resolution × Resolution := (⟨labelled, branches, 0⟩, ⟨labelled, branches, -1⟩)
  for _ in [0 : maxSteps] do
    if lo.pc != hi.pc then throw readsUnknown
    if until_ lo then return (lo, hi)
    let (regs, bytes, flags) := if lo.data == hi.data then ([], [], false) else differing lo.data hi.data
    let text := " ".intercalate ((exe.directivesAtAddress lo.pc).map (Print.directive ·.directive))
    if flags || (namedRegs text).any regs.contains then throw readsUnknown
    match rlo.run [] (Executable.step exe lo .done), rhi.run [] (Executable.step exe hi .done) with
    | .ok (lo', rlo', reads), .ok (hi', rhi', _) =>
      if reads.any fun (a, b) => bytes.any fun x => a ≤ x ∧ x < b then throw readsUnknown
      (lo, hi, rlo, rhi) := (lo', hi', rlo', rhi')
    | .error e, .error e' => throw (if e == e' then e else readsUnknown)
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
in which an instruction may read one is an error of the whole, as is one with too many choices, and one
with an access outside the stack mapping: that is a rule of the harness, which maps only the stack, not of
the model. -/
def runOutcomes (exe : Executable) (init : MachineState) (until_ : MachineState → Bool) : Except String Outcomes := do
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
      else if e == readsUnknown || e.startsWith "more than" || e.startsWith outsideStackError then throw e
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
instance : Gen SysReg := ⟨gen_ctors% SysReg⟩
instance : Gen PACKey := ⟨gen_ctors% PACKey⟩
instance : Gen BTITargets := ⟨gen_ctors% BTITargets⟩

-- Bit positions, bitfield bounds and condition flags are in 0..63.
instance : Gen Nat := ⟨oneOf #[nextNat 16, nextNat 32, nextNat 64]⟩
instance : Gen Int64 := ⟨genInt64 #[3, 6, 8, 12, 16, 32, 64]⟩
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
instance : Gen Kraken.AArch64.Literal := ⟨gen_ctors% Kraken.AArch64.Literal⟩
instance : Gen AddrOrLit := ⟨gen_ctors% AddrOrLit⟩
instance : Gen ExtOrImmReg := ⟨gen_ctors% ExtOrImmReg⟩
instance : Gen Instr := ⟨gen_ctors% Operation⟩

def runAssembler (path : System.FilePath) : IO IO.Process.Output := do
  let searchPath := ((← IO.getEnv "PATH").getD "").splitOn ":"
  -- As `asm_tests.py`'s `MARCH`.
  let march := "-march=armv8-a+rcpc"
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

-- Loads a random 64-bit value into a general-purpose register.
def genSeed : GenM String := do
  let r := Kraken.AArch64.Print.xreg .W64 (← gen)
  let ldr := s!"ldr {r}, ={← nextNat (2 ^ 64)}"
  if ← pick #[true, false] then return ldr
  -- Also push it onto the stack, moving sp into the mapped stack region so positive-offset
  -- and post-indexed [sp, ...] accesses are in bounds and see non-0xff data.
  return s!"{ldr}\nstr {r}, [sp, #-16]!"

/-- A load-exclusive and then a store-exclusive, on a 16-byte aligned slot of the stack mapping. Two in
five match the load-exclusive's address, size and number of registers. The others are any store-exclusive
at its address, one of its size and another number of registers there (or none, so another try), or any
aligned store-exclusive up to 64 bytes above. The registers are distinct, so no register constraint is
unpredictable. -/
def genChoice : GenM String := do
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
  let ((sstem, _, sw, spair), off) ← oneOf #[pure (lkind, 0), pure (lkind, 0),
    return (← pick kinds, 0), return (← pick otherCount, 0),
    do let k ← pick kinds; return (k, k.2.1 * (1 + (← nextNat 4)))]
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
    let exe := Program.fakeLayout prog
    let := exe.labels
    return exe.withAddresses.map fun d : Kraken.Addressable Directive =>
      { d with directive := fun s p h =>
          let e := d.directive.interp s p (fun s => .done ⟨s, p.upper⟩) (fun _ _ => .unimplemented "jump")
          (runInStack h e).toOption.map fun st => (st.data, e.deterministic) }
  summarize := summarize
  genInstr := Kraken.AArch64.Print.instr <$> gen
  runAssembler := runAssembler
  genSeed := genSeed
  defineAllFlagsInstr := "adds x0, x0, x0"
  genChoice := genChoice
  outcomes asmCode := do
    let .ok (exe, init, until_) ← (parseProgram asmCode initData.regs).toBaseIO | return none
    let .ok o := runOutcomes exe init until_ | return none
    return if o.states.isEmpty then none else some (o.states, o.labelled)

public def main (args : List String) : IO UInt32 := do
  if let some code ← fuzzConfig.handleCli? args then return code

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
        let (exe, init, until_) ← parseProgram asmCode initRegs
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
