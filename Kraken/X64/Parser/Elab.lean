module

public import Kraken.X64.Syntax
public meta import Kraken.X64.Syntax
public import Kraken.X64.Parser.Syntax
public meta import Kraken.X64.Parser.Syntax
public import Lean
public meta import Lean

/-!
Operands may contain antiquotations (`%❰t❱`, `❰t❱`), whose value is only known as a term, so everything
from operands upwards is elaborated to `Expr`s. The widths of an instruction are kept in the `X64ElabM` state
rather than threaded through the operand elaborators: a register reports its width, which must agree with
what the mnemonic suffix and the other operands determined; immediates and memory operands are valid at any
width and simply use the instruction's. Where bare `❰t❱` matches nested categories, parser priorities choose
the widest type (`Operand w` / `RegOrMem w` / `RelRegOrMem` over `ConstExpr` over `Label`, into which
narrower types coerce).
-/

namespace Kraken.X64.Parser

open Lean Meta Elab Kraken.Parser
open Term hiding mkConst  -- `mkConst` is the pure `Lean.mkConst`, not the environment lookup `Term.mkConst`

public section

-- ============================================================================
-- Elaboration Monad: Operation & Address Widths
-- ============================================================================

structure X64ElabM.State where
  /-- Operand width of the scope being elaborated, of type `Width` (for regular instructions and
      memory address calculations) or `AvxWidth` (for AVX instructions): either a concrete value or
      a metavariable if it has not been inferred yet. Usually, instructions only have one operand
      width, with exceptions such as `.movsx` or `.movzx`. -/
  operandWidth : Expr
  /-- Whether the instruction has a memory operand, and if so, its address width: a metavariable if
      no register determines it, see `elabInstr` -/
  addressWidth? : Option Expr := none

abbrev X64ElabM := StateRefT X64ElabM.State TermElabM

/-- Run the elaboration of an instruction with operation width type `W` (`Width` or `AvxWidth`),
    initialized to `width?` when already known or a fresh metavariable of type `W` otherwise. -/
nonrec def X64ElabM.run' {W α : Type} [ToExpr W] (x : X64ElabM α) (width? : Option W := none) : TermElabM α := do
  let operandWidth ← (toExpr <$> width?).getDM (mkFreshExprMVar (toTypeExpr W))
  x.run' { operandWidth }

def evalWidth? (wExpr : Expr) : Option Width := [Width.W8, .W16, .W32, .W64].find? (toExpr · == wExpr)

def evalAvxWidth? (wExpr : Expr) : Option AvxWidth := [AvxWidth.W128, .W256, .W512].find? (toExpr · == wExpr)

/-- Print a `Width` or `AvxWidth` expression as values if possible, using its `ToString` instance -/
private def ppWidth (wExpr : Expr) : MetaM MessageData := do
  let wExpr ← instantiateMVars wExpr  -- an assigned metavariable is not syntactically `Width.W64`
  if let some wValue := evalWidth? wExpr then return m!"{wValue}"
  if let some wValue := evalAvxWidth? wExpr then return m!"{wValue}"
  return m!"{wExpr}"

/-- The operation width of the current instruction. May be of type `Width` or `Avx` depending on the instruction -/
def getOperandWidth : X64ElabM Expr :=
  return (← get).operandWidth

/-- Record that the current operand has width `w`, which must agree with the width already determined by
    the already processed part of the instruction. -/
def setOperandWidth (w : Expr) : X64ElabM Unit := do
  let w' ← getOperandWidth
  unless ← isDefEq w' w do throwError "type error: {← ppWidth w'} != {← ppWidth w}"

/-- Apply `f`, whose first argument is a width (a constructor `c {w} ...` or a type `T w`), to the
    instruction's operation width and to `args`. -/
def mkAppWidth (f : Expr) (args : Array Expr := #[]) : X64ElabM Expr :=
  return mkAppN (f.app <| ← getOperandWidth) args

/-- The constructor `c` of an operation whose operands are 128 bits wide. -/
def mkXmmOp (c : Name) : X64ElabM Expr := do
  setOperandWidth (toExpr AvxWidth.W128)
  return mkConst c

/-- Run `body` with its own operation width, initially `w?`, and return the width it determined. -/
private def withOperandWidth {α : Type} (w? : Option Width) (body : X64ElabM α) : X64ElabM (α × Expr) := do
  let saved ← getOperandWidth
  let w ← match w? with
    | some w => pure (toExpr w)
    | none => mkFreshExprMVar (toTypeExpr Width)
  modify ({ · with operandWidth := w })
  try
    let res ← body
    pure (res, ← instantiateMVars w)
  finally
    modify ({ · with operandWidth := saved })

/-- Run `body` at the AVX operation width `w`, for the one operand of a mixed-width instruction. -/
private def withAvxOperandWidth {α : Type} (w : AvxWidth) (body : X64ElabM α) : X64ElabM α := do
  let saved ← getOperandWidth
  modify ({ · with operandWidth := toExpr w })
  try body finally modify ({ · with operandWidth := saved })

/-- Run `body` with its own operation width, initially `w?`, and return the width it determined. -/
private def withOperandWidth' {α : Type} (w? : Option Width) (body : X64ElabM α) : X64ElabM (α × Expr) := do
  let w ← (toExpr <$> w?).getDM (mkFreshExprMVar (toTypeExpr Width))
  let (res, {operandWidth, ..}) ← body.run {operandWidth := w}
  pure (res, operandWidth)

/-- Elaborate a memory operand: the widths its registers report make up the address width of the
    instruction, not its operation width. x86 instructions take at most one memory operand. -/
def computingAddrWidth {α : Type} (body : X64ElabM α) : X64ElabM α := do
  let (res, w) ← withOperandWidth none body
  if (← get).addressWidth?.isSome then throwError "can't have two memory operands"
  modify ({ · with addressWidth? := some w })
  pure res

/-- Elaborate the source operand of an unsuffixed widening move (`movsx`/`movzx`) in its own operation
    width, which must be narrower than the instruction's; checked once both are known. Returns the
    source width. -/
def withOperandWidthUnderCurrent {α : Type} (body : X64ElabM α) : X64ElabM (α × Expr) := do
  let (res, wSrc) ← withOperandWidth none body
  checkUnder wSrc
  pure (res, wSrc)
where
  checkUnder (wSrc) : X64ElabM Unit := do
    let wDst ← instantiateMVars (← getOperandWidth)
    if let (some s, some d) := (evalWidth? wSrc, evalWidth? wDst) then
      unless s.bits < d.bits do throwError "source width {s} must be narrower than destination width {d}"

/-- Elaborate a regular instruction via `body` and build `Instr.regular` from the resulting operation
    and widths. The operation width may be fixed upfront via `width?`; otherwise it must be determined
    by the operands, unless `ifUndetermined` provides a default (`push`/`pop` default to 64 bits). -/
def mkRegularInstr (body : X64ElabM Expr) (width? : Option Width := none)
    (ifUndetermined : Option Width := none) : TermElabM Expr :=
  X64ElabM.run' (width? := width?) do
    let op ← body
    let w ← instantiateMVars (← getOperandWidth)
    if w.isMVar then
      let d ← ifUndetermined.getDM <| throwError "could not infer operand width"
      w.mvarId!.assign (toExpr d)
    let aw ← (← get).addressWidth?.getDM (mkFreshExprMVar (mkConst ``Width))
    instantiateMVars (mkApp4 (mkConst ``Instr.regular) aw w op (toExpr false))

/-- Elaborate an AVX instruction via `body` and build `Instr.avx` from the resulting operation and widths. -/
def mkAvxInstr (body : X64ElabM Expr) (width? : Option AvxWidth := none) : TermElabM Expr :=
  X64ElabM.run' (W := AvxWidth) (width? := width?) do
    let op ← body
    let w ← instantiateMVars (← getOperandWidth)
    if w.isMVar then throwError "could not infer operand width"
    let aw ← (← get).addressWidth?.getDM (mkFreshExprMVar (mkConst ``Width))
    instantiateMVars (mkApp3 (mkConst ``Instr.avx) aw w op)

/-- Elaborate the term `t` of an antiquotation at the type `ty` expected by its position. Elaboration is
    forced to finish here (`withSynthesize`) because the instruction inspects the result right away: the
    unification of `ty` against `t`'s type is what determines the operation width, and `mkRegularInstr`
    rejects a width that is still a metavariable. A postponed `t` would leave a placeholder of type `ty`
    behind, with the width undetermined. A type mismatch aborts the instruction instead of being recovered
    as `sorry`. -/
def elabAntiquot (t : Term) (ty : Expr) : TermElabM Expr :=
  withoutErrToSorry <| withSynthesize <| elabTermEnsuringType t ty

-- ============================================================================
-- Constant Expression Elaboration
-- ============================================================================

/-- Elaborate an `x64_ident` syntax node into an `Expr` of type `Label`. -/
def elabIdent (stx : TSyntax `x64_ident) : TermElabM Expr := withRef stx do
  match stx with
  | `(x64_ident| ❰ $t ❱) => elabAntiquot t (mkConst ``Label)
  | _ => return toExpr (← getAsmIdent stx)

/-- Elaborate an `x64_ident` into a `ConstExpr`: a label, or `.` for the address of the current
    instruction. -/
def elabConstExprIdent (id : TSyntax `x64_ident) : TermElabM Expr := do
  if let .node _ _ #[.atom _ "."] := id.raw then return mkConst ``ConstExpr.before_current_instruction
  return (mkApp (mkConst ``ConstExpr.label) <| ← elabIdent id)

/-- Elaborate `sym@mod` into an `Expr` of type `ConstExpr`. PC-relative modifiers (`SymModifier.pcRelative`)
    are rejected unless `allowPcRel`: elsewhere the assembler would make them relative to the place they are
    stored, which `ConstExpr.sym` does not model. -/
def elabSym (sym : Expr) (mod : TSyntax `ident) (allowPcRel : Bool) : TermElabM Expr := withRef mod do
  let m ← match mod.getId.toString.toLower with
    | "gotpcrel" => pure SymModifier.got
    | "plt" => pure .plt
    | "tpoff" => pure .tpoff
    | "gottpoff" => pure .gottpoff
    | "tlsgd" => pure .tlsgd
    | "tlsld" => pure .tlsld
    | "dtpoff" => pure .dtpoff
    | _ => throwError "unsupported symbol modifier `@{mod.getId}`"
  unless allowPcRel || !m.pcRelative do
    throwError "`@{m}` is PC-relative, so it is only supported in a `(%rip)` displacement or a branch target"
  return mkApp2 (mkConst ``ConstExpr.sym) (toExpr m) sym

/-- Elaborate an `x64_const` syntax node into an `Expr` of type `ConstExpr`, admitting PC-relative symbol
    modifiers if `allowPcRel` (see `elabSym`). -/
def elabConstExpr (stx : TSyntax `x64_const) (allowPcRel := false) : TermElabM Expr := withRef stx do
  match stx with
  | `(x64_const| ❰ $t ❱) => elabAntiquot t (mkConst ``ConstExpr)
  | `(x64_const| +$n:num)
  | `(x64_const| $n:num) =>
    let i ← Int64.ofNatNoOverflow (getAsmNat n)
    pure (toExpr (ConstExpr.int64 i))
  | `(x64_const| -$n:num) =>
    let i ← Int64.ofIntNoOverflow (-(Int.ofNat (getAsmNat n)))
    pure (toExpr (ConstExpr.int64 i))
  | `(x64_const| $id:x64_ident + $n:num) =>
    let s ← elabConstExprIdent id
    let i ← withRef n <| Int64.ofNatNoOverflow (getAsmNat n)
    pure (mkApp2 (mkConst ``ConstExpr.add) s (toExpr (ConstExpr.int64 i)))
  | `(x64_const| $id:x64_ident - $n:num) =>
    let s ← elabConstExprIdent id
    let i ← withRef n <| Int64.ofNatNoOverflow (getAsmNat n)
    pure (mkApp2 (mkConst ``ConstExpr.sub) s (toExpr (ConstExpr.int64 i)))
  | `(x64_const| $a:x64_ident - $b:x64_ident) =>
    pure (mkApp2 (mkConst ``ConstExpr.sub) (← elabConstExprIdent a) (← elabConstExprIdent b))
  | `(x64_const| $id:x64_ident) =>
    elabConstExprIdent id
  | `(x64_const| $id:x64_ident@$m:ident) =>
    elabSym (← elabIdent id) m allowPcRel
  | `(x64_const| $id:x64_ident@$m:ident + $n:num) =>
    let s ← elabSym (← elabIdent id) m allowPcRel
    let i ← withRef n <| Int64.ofNatNoOverflow (getAsmNat n)
    pure (mkApp2 (mkConst ``ConstExpr.add) s (toExpr (ConstExpr.int64 i)))
  | `(x64_const| $id:x64_ident@$m:ident - $n:num) =>
    let s ← elabSym (← elabIdent id) m allowPcRel
    let i ← withRef n <| Int64.ofNatNoOverflow (getAsmNat n)
    pure (mkApp2 (mkConst ``ConstExpr.sub) s (toExpr (ConstExpr.int64 i)))
  | _ => throwError "invalid constant expression"

/-- The constant of an `x64_imm` (`$const`). -/
def getImmConst (stx : TSyntax `x64_imm) : TermElabM (TSyntax `x64_const) := withRef stx do
  match stx with
  | ⟨.node _ _ #[.atom _ "$", c]⟩ => pure ⟨c⟩
  | _ => throwError "invalid immediate operand"

/-- Extract the symbol name of a `$sym` immediate, which Lean parses as an antiquotation node. -/
def getAntiquotSym (stx : Syntax) : TermElabM String := withRef stx do
  unless stx.isAntiquot do throwError "invalid operand"
  let name := stx.getAntiquotTerm.getId
  if name.isAnonymous then throwError "invalid operand"
  pure name.toString

/-- Elaborate the left operand of a symbolic immediate, a `$sym` antiquotation node or `$sym@mod` (see the
    grammar), into an `Expr` of type `ConstExpr`. -/
def elabImmSym (stx : TSyntax `x64_operand) : TermElabM Expr := withRef stx do
  match stx with
  | `(x64_operand| $sym:x64_operand@$m:ident) =>
    elabSym (toExpr (← getAntiquotSym sym.raw)) m (allowPcRel := false)
  | _ => return toExpr (ConstExpr.label (← getAntiquotSym stx.raw))

/-- Elaborate an `x64_imm` (`$const` or `$sym` antiquotation) into an `Expr` of type `ConstExpr`. -/
def elabImm (stx : TSyntax `x64_imm) : TermElabM Expr := withRef stx do
  if stx.raw.isAntiquot then
    return toExpr (ConstExpr.label (← getAntiquotSym stx.raw))
  else
    elabConstExpr (← getImmConst stx)

-- ============================================================================
-- Register Evaluation & Elaboration
-- ============================================================================

/-- Evaluate an `x64_reg` syntax node into a general-purpose register and its width. -/
def evalReg (stx : TSyntax `x64_reg) : TermElabM ((w : Width) × Reg w) := withRef stx do
  let `(x64_reg| %$r:x64_reg_name) := stx
    | throwError "expected general-purpose register"
  let (stem, sfx) ← splitSuffixed r
  let legacy64 : String → Option Reg64
    | "ax" | "a" => some .rax | "bx" | "b" => some .rbx
    | "cx" | "c" => some .rcx | "dx" | "d" => some .rdx
    | "si"       => some .rsi | "di"       => some .rdi
    | "sp"       => some .rsp | "bp"       => some .rbp
    | _          => none
  let ext64 : String → Option Reg64
    | "r8"  => some .r8  | "r9"  => some .r9  | "r10" => some .r10 | "r11" => some .r11
    | "r12" => some .r12 | "r13" => some .r13 | "r14" => some .r14 | "r15" => some .r15
    | _     => none
  match stem, sfx with
  -- 64-bit legacy registers (`%rax`..`%rbp`)
  | "r", s =>
    let some reg := legacy64 s | throwError "invalid 64-bit register"
    pure ⟨.W64, .low reg .W64⟩
  -- 32-bit legacy registers (`%eax`..`%ebp`)
  | "e", s =>
    let some reg := legacy64 s | throwError "invalid 32-bit register"
    pure ⟨.W32, .low reg .W32⟩
  -- 8-bit high byte registers (`%ah`, `%bh`, `%ch`, `%dh`)
  | "a", "h" => pure ⟨.W8, .ah⟩
  | "b", "h" => pure ⟨.W8, .bh⟩
  | "c", "h" => pure ⟨.W8, .ch⟩
  | "d", "h" => pure ⟨.W8, .dh⟩
  -- 16-bit accumulator/base/counter/data registers (`%ax`, `%bx`, `%cx`, `%dx`)
  | s, "x" =>
    let some reg := legacy64 s | throwError "invalid 16-bit register"
    pure ⟨.W16, .low reg .W16⟩
  -- 8-bit low legacy registers (`%al`..`%dl`, `%sil`..`%bpl`)
  | s, "l" =>
    let some reg := legacy64 s | throwError "invalid 8-bit register"
    pure ⟨.W8, .low reg .W8⟩
  -- Unsuffixed registers: 64-bit extended (`%r8`..`%r15`) or 16-bit index/pointer (`%si`..`%bp`)
  | s, "" =>
    if let some reg := ext64 s then pure ⟨.W64, .low reg .W64⟩
    else if let some reg := legacy64 s then pure ⟨.W16, .low reg .W16⟩
    else throwError "invalid register"
  -- 32-bit extended registers (`%r8d`..`%r15d`)
  | s, "d" =>
    let some reg := ext64 s | throwError "invalid 32-bit extended register"
    pure ⟨.W32, .low reg .W32⟩
  -- 16-bit extended registers (`%r8w`..`%r15w`)
  | s, "w" =>
    let some reg := ext64 s | throwError "invalid 16-bit extended register"
    pure ⟨.W16, .low reg .W16⟩
  -- 8-bit extended registers (`%r8b`..`%r15b`)
  | s, "b" =>
    let some reg := ext64 s | throwError "invalid 8-bit extended register"
    pure ⟨.W8, .low reg .W8⟩
  | _, _ => throwError "expected general-purpose register"

/-- Elaborate an `x64_reg` into an `Expr` of type `Reg w`, where `w` is the operation width of the
    instruction: a concrete register determines it, an antiquotation `%❰t❱` is elaborated at it. -/
def elabReg (stx : TSyntax `x64_reg) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_reg| %❰ $t ❱) =>
    elabAntiquot t (← mkAppWidth (mkConst ``Reg))
  | _ =>
    let ⟨w, reg⟩ ← evalReg stx
    setOperandWidth (toExpr w)
    pure (toExpr reg)

/-- Evaluate an `x64_avx_reg` syntax node into an AVX vector register and its width. -/
def evalAvxReg (stx : TSyntax `x64_avx_reg) : TermElabM ((w : AvxWidth) × AvxReg w) := withRef stx do
  let `(x64_avx_reg| %$r:x64_avx_reg_name) := stx
    | throwError "expected AVX register"
  let (stem, sfx) ← splitSuffixed r
  let mm ← match sfx with
    | "0"  => pure RegMm.mm0  | "1"  => pure RegMm.mm1  | "2"  => pure RegMm.mm2  | "3"  => pure RegMm.mm3
    | "4"  => pure RegMm.mm4  | "5"  => pure RegMm.mm5  | "6"  => pure RegMm.mm6  | "7"  => pure RegMm.mm7
    | "8"  => pure RegMm.mm8  | "9"  => pure RegMm.mm9  | "10" => pure RegMm.mm10 | "11" => pure RegMm.mm11
    | "12" => pure RegMm.mm12 | "13" => pure RegMm.mm13 | "14" => pure RegMm.mm14 | "15" => pure RegMm.mm15
    | "16" => pure RegMm.mm16 | "17" => pure RegMm.mm17 | "18" => pure RegMm.mm18 | "19" => pure RegMm.mm19
    | "20" => pure RegMm.mm20 | "21" => pure RegMm.mm21 | "22" => pure RegMm.mm22 | "23" => pure RegMm.mm23
    | "24" => pure RegMm.mm24 | "25" => pure RegMm.mm25 | "26" => pure RegMm.mm26 | "27" => pure RegMm.mm27
    | "28" => pure RegMm.mm28 | "29" => pure RegMm.mm29 | "30" => pure RegMm.mm30 | "31" => pure RegMm.mm31
    | _    => throwError "invalid AVX register index '{sfx}'"
  match stem with
  | "xmm" => pure ⟨.W128, .xmm mm⟩
  | "ymm" => pure ⟨.W256, .ymm mm⟩
  | "zmm" => pure ⟨.W512, .zmm mm⟩
  | _     => throwError "invalid AVX register prefix '{stem}'"

/-- Elaborate an `x64_avx_reg` into an `Expr` of type `AvxReg w`, where `w` is the operation width of the
    instruction. -/
def elabAvxReg (stx : TSyntax `x64_avx_reg) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_avx_reg| %❰ $t ❱) =>
    elabAntiquot t (← mkAppWidth (mkConst ``AvxReg))
  | _ =>
    let ⟨w, reg⟩ ← evalAvxReg stx
    setOperandWidth (toExpr w)
    pure (toExpr reg)

/-- Evaluate a low register for memory addressing (rejecting `%ah`/`%bh`/`%ch`/`%dh`). -/
def evalLowReg (stx : TSyntax `x64_reg) : TermElabM (Width × Reg64) := withRef stx do
  let ⟨w, r⟩ ← evalReg stx
  match r with
  | .low r64 _ => pure (w, r64)
  | _ => throwError "high byte register cannot be used for an addrexpr"

/-- Elaborate a low register for memory addressing into an `Expr` of type `Reg64`, reporting its width
    (the address width, see `computingAddrWidth`); an antiquotation `%❰t❱` is elaborated at `Reg64` and
    denotes a 64-bit address. -/
def elabLowReg (stx : TSyntax `x64_reg) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_reg| %❰ $t ❱) =>
    setOperandWidth (toExpr Width.W64)
    elabAntiquot t (mkConst ``Reg64)
  | _ =>
    let (w, r) ← evalLowReg stx
    setOperandWidth (toExpr w)
    pure (toExpr r)

/-- Elaborate a base register for memory addressing (`%rip` or a low GPR) into an `Expr` of type
    `RegOrRip`. -/
def elabRegOrRip (stx : TSyntax `x64_reg_or_rip) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_reg_or_rip| %rip) =>
    setOperandWidth (toExpr Width.W64)
    pure (toExpr RegOrRip.rip)
  | `(x64_reg_or_rip| %eip) =>
    setOperandWidth (toExpr Width.W32)
    pure (toExpr RegOrRip.rip)
  | `(x64_reg_or_rip| $r:x64_reg) =>
    return mkApp (mkConst ``RegOrRip.reg) (← elabLowReg r)
  | _ => throwError "expected memory base register"

-- ============================================================================
-- Memory & General Operand Elaboration
-- ============================================================================

/-- Evaluate a numeric memory index scale (`1`, `2`, `4`, or `8`) into its corresponding `Width`. -/
def evalScale (stx : TSyntax `num) : X64ElabM Width := withRef stx do
  match getAsmNat stx with
  | 1 => pure .W8
  | 2 => pure .W16
  | 4 => pure .W32
  | 8 => pure .W64
  | s => throwError "invalid scale {s}, must be 1, 2, 4, or 8"

/-- Evaluate a segment override (`%fs:` or `%gs:`). -/
def evalSeg (stx : TSyntax `x64_seg) : X64ElabM Segment := withRef stx do
  match stx with
  | `(x64_seg| %fs:) => pure .fs
  | `(x64_seg| %gs:) => pure .gs
  | _ => throwError "invalid segment override"

/-- Elaborate an `x64_mem` syntax node into an `Expr` of type `AddrExpr`, recording the instruction's
    address width. -/
def elabMem (stx : TSyntax `x64_mem) : X64ElabM Expr := withRef stx <| computingAddrWidth do
  match stx with
  | `(x64_mem| $[$seg?:x64_seg]? $[$disp?:x64_const]?($baseStx:x64_reg_or_rip $[, $idxStx?:x64_reg $[, $scStx??:num]?]?)) =>
    let base ← elabRegOrRip baseStx
    let disp ← match disp? with
      | some disp =>
        let disp ← elabConstExpr disp (allowPcRel := base.isConstOf ``RegOrRip.rip)
        if base.isConstOf ``RegOrRip.rip && !disp.isAppOfArity ``ConstExpr.int64 1 then
          pure <| mkApp2 (mkConst ``ConstExpr.sub) disp (mkConst ``ConstExpr.after_current_instruction)
        else pure disp
      | none => pure <| toExpr (ConstExpr.int64 0)
    let scale ← (evalScale <$> scStx??.join).getD (pure .W8)
    let idx? ← idxStx?.mapM fun idx => do
        let idx ← elabLowReg idx
        pure (mkApp2 (mkConst ``AddrIndex.mk) idx (toExpr scale))
    mkAddrExpr (← seg?.mapM evalSeg) disp (some base) idx?
  | `(x64_mem| $[$seg?:x64_seg]? $[$disp?:x64_const]?(, $idxStx:x64_reg $[, $scStx?:num]?)) =>
    let disp ← (elabConstExpr <$> disp?).getD (pure <| toExpr (ConstExpr.int64 0))
    let scale ← (evalScale <$> scStx?).getD (pure .W8)
    let idx ← elabLowReg idxStx
    mkAddrExpr (← seg?.mapM evalSeg) disp none (some (mkApp2 (mkConst ``AddrIndex.mk) idx (toExpr scale)))
  | `(x64_mem| $[$seg?:x64_seg]? $disp:x64_const) =>
    let d ← elabConstExpr disp
    mkAddrExpr (← seg?.mapM evalSeg) d
  | _ => throwError "invalid memory operand"
where
  /-- `AddrExpr.mk base? idx? disp seg?`, with `base? : Option RegOrRip` and `idx? : Option AddrIndex`. -/
  mkAddrExpr (seg? : Option Segment) (disp : Expr) (base? : Option Expr := none) (idx? : Option Expr := none) :
      Id Expr :=
    let optionify (ty : Name) : Option Expr → Expr
      | some e => mkApp2 (Lean.mkConst ``Option.some [0]) (Lean.mkConst ty) e
      | none => mkApp (Lean.mkConst ``Option.none [0]) (Lean.mkConst ty)
    return mkApp4 (Lean.mkConst ``AddrExpr.mk) (optionify ``RegOrRip base?) (optionify ``AddrIndex idx?) disp
      (toExpr seg?)

/-- Elaborate an `x64_reg_or_mem` into an `Expr` of type `RegOrMem w`. -/
def elabRegOrMem (stx : TSyntax `x64_reg_or_mem) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_reg_or_mem| $r:x64_reg) => mkAppWidth (mkConst ``RegOrMem.reg) #[← elabReg r]
  | `(x64_reg_or_mem| $m:x64_mem) => mkAppWidth (mkConst ``RegOrMem.mem) #[← elabMem m]
  | _ => throwError "expected register or memory operand"

/-- Elaborate an `x64_operand` in a position that admits no immediate (a destination) into an `Expr` of
    type `RegOrMem w`. -/
def elabRegOrMemOperand (stx : TSyntax `x64_operand) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_operand| $rm:x64_reg_or_mem) => elabRegOrMem rm
  | `(x64_operand| ❰ $t ❱) => elabAntiquot t (← mkAppWidth (mkConst ``RegOrMem))
  | _ => throwError "expected register or memory operand, got $"

/-- Elaborate an `x64_operand` into an `Expr` of type `Operand w`. -/
def elabOperand (stx : TSyntax `x64_operand) : X64ElabM Expr := withRef stx do
  let imm (ce : Expr) : X64ElabM Expr := mkAppWidth (mkConst ``Operand.imm) #[ce]
  if stx.raw.isAntiquot then
    imm (toExpr (ConstExpr.label (← getAntiquotSym stx.raw)))
  else match stx with
  | `(x64_operand| $rm:x64_reg_or_mem) => mkAppWidth (mkConst ``Operand.regOrMem) #[← elabRegOrMem rm]
  | `(x64_operand| $i:x64_imm) => imm (← elabImm i)
  | `(x64_operand| ❰ $t ❱) => elabAntiquot t (← mkAppWidth (mkConst ``Operand))
  | `(x64_operand| $_:x64_operand@$_:ident) => imm (← elabImmSym stx)
  -- `$sym ± n` / `$sym - b`: the left operand is the `$sym` (or `$sym@mod`) node (see the grammar).
  | `(x64_operand| $sym:x64_operand + $n:num) =>
    let i ← withRef n <| Int64.ofNatNoOverflow (getAsmNat n)
    imm (mkApp2 (mkConst ``ConstExpr.add) (← elabImmSym sym) (toExpr (ConstExpr.int64 i)))
  | `(x64_operand| $sym:x64_operand - $n:num) =>
    let i ← withRef n <| Int64.ofNatNoOverflow (getAsmNat n)
    imm (mkApp2 (mkConst ``ConstExpr.sub) (← elabImmSym sym) (toExpr (ConstExpr.int64 i)))
  | `(x64_operand| $sym:x64_operand - $b:x64_ident) =>
    imm (mkApp2 (mkConst ``ConstExpr.sub) (← elabImmSym sym) (← elabConstExprIdent b))
  | _ => throwError "invalid operand"

/-- Elaborate an `x64_avx_operand` into an `Expr` of type `AvxRegOrMem w`. -/
def elabAvxRegOrMem (stx : TSyntax `x64_avx_operand) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_avx_operand| $r:x64_avx_reg) => mkAppWidth (mkConst ``AvxRegOrMem.avx) #[← elabAvxReg r]
  | `(x64_avx_operand| $m:x64_mem) => mkAppWidth (mkConst ``AvxRegOrMem.mem) #[← elabMem m]
  | `(x64_avx_operand| ❰ $t ❱) => elabAntiquot t (← mkAppWidth (mkConst ``AvxRegOrMem))
  | _ => throwError "expected AVX register or memory operand"

/-- Elaborate a relative branch target (`RelRegOrMem`) from an `x64_operand`. -/
def elabRelTarget (stx : TSyntax `x64_operand) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_operand| $r:x64_reg) =>
    let (reg, w) ← withOperandWidth none (elabReg r)
    unless ← isDefEq w (toExpr Width.W64) do
      throwError "expected a 64-bit register in relative addressing position"
    pure (mkApp (mkConst ``RelRegOrMem.reg) reg)
  | `(x64_operand| $id:x64_ident) => rel (← elabConstExprIdent id)
  | `(x64_operand| $c:x64_const) =>
    -- A label or `.` with an offset, or a symbol with a modifier (`sym@PLT`), is a relative target.
    match c with
    | `(x64_const| $_:x64_ident + $_:num) | `(x64_const| $_:x64_ident - $_:num) => rel (← elabConstExpr c)
    | _ =>
      unless hasSymModifier c do throwError "absolute branch targets are not supported"
      rel (← elabConstExpr c (allowPcRel := true))
  | `(x64_operand| $m:x64_mem) =>
    return mkApp (mkConst ``RelRegOrMem.mem) (← elabMem m)
  | `(x64_operand| ❰ $t ❱) =>
    elabAntiquot t (mkConst ``RelRegOrMem)
  | _ => throwError "invalid branch target operand"
where
  /-- The target `c` (a label or `.`, with an offset), relative to the end of the instruction. -/
  rel (c : Expr) : X64ElabM Expr :=
    pure <| mkApp (mkConst ``RelRegOrMem.rel) <|
      mkApp2 (mkConst ``ConstExpr.sub) c (mkConst ``ConstExpr.after_current_instruction)

/-- Elaborate the target of `call *t`/`jmp *t`: a register or memory operand. -/
def elabIndirectTarget (stx : TSyntax `x64_reg_or_mem) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_reg_or_mem| $r:x64_reg) => elabRelTarget (← `(x64_operand| $r:x64_reg))
  | `(x64_reg_or_mem| $m:x64_mem) => return mkApp (mkConst ``RelRegOrMem.mem) (← elabMem m)
  | _ => throwError "invalid indirect branch target"

/-- Elaborate an `x64_shift_count` (`$imm` or `%cl`) into an `Expr` of type `ShiftCountExpr`. -/
def elabShiftCount (stx : TSyntax `x64_shift_count) : TermElabM Expr := withRef stx do
  if stx.raw.isAntiquot then
    let s ← getAntiquotSym stx.raw
    pure (toExpr (ShiftCountExpr.imm8 (.label s)))
  else match stx with
  | `(x64_shift_count| %cl) => pure (toExpr ShiftCountExpr.cl)
  | `(x64_shift_count| $imm:x64_imm) =>
    return mkApp (mkConst ``ShiftCountExpr.imm8) (← elabImm imm)
  | _ => throwError "expected immediate or %cl shift count"

/-- Elaborate an immediate `x64_operand` (`$imm`, `$sym`, `$sym ± n`) into an `Expr` of type `ConstExpr`. -/
def elabImmOperand (stx : TSyntax `x64_operand) : TermElabM Expr := withRef stx do
  if stx.raw.isAntiquot then
    return toExpr (ConstExpr.label (← getAntiquotSym stx.raw))
  else match stx with
  | `(x64_operand| $i:x64_imm) => elabImm i
  | `(x64_operand| $_:x64_operand@$_:ident) => elabImmSym stx
  | `(x64_operand| $sym:x64_operand + $n:num) =>
    let i ← withRef n <| Int64.ofNatNoOverflow (getAsmNat n)
    return mkApp2 (mkConst ``ConstExpr.add) (← elabImmSym sym) (toExpr (ConstExpr.int64 i))
  | `(x64_operand| $sym:x64_operand - $n:num) =>
    let i ← withRef n <| Int64.ofNatNoOverflow (getAsmNat n)
    return mkApp2 (mkConst ``ConstExpr.sub) (← elabImmSym sym) (toExpr (ConstExpr.int64 i))
  | `(x64_operand| $sym:x64_operand - $b:x64_ident) =>
    return mkApp2 (mkConst ``ConstExpr.sub) (← elabImmSym sym) (← elabConstExprIdent b)
  | _ => throwError "expected immediate operand"

-- ============================================================================
-- Mnemonic Suffixes & Constructors
-- ============================================================================

/-- Evaluate the operand-width suffix of a mnemonic (`""`, `"b"`, `"w"`, `"l"`, `"q"`). -/
def evalWidthSuffix : String → TermElabM (Option Width)
  | ""  => return none
  | "b" => return (some .W8)
  | "w" => return (some .W16)
  | "l" => return (some .W32)
  | "q" => return (some .W64)
  | sfx => throwError "invalid operand width suffix '{sfx}'"

/-- Split a width-suffixed mnemonic into its `(stem, width?)` pair. -/
def splitWidthSuffixed (stx : Syntax) : TermElabM (String × Option Width) := withRef stx do
  let (stem, sfx) ← splitSuffixed stx
  return (stem, ← evalWidthSuffix sfx)

/-- Evaluate the operand-width suffix of a single-stem mnemonic (`imul*`, `lea*`, `push*`, ...). -/
def evalSuffixWidth? (stx : Syntax) : TermElabM (Option Width) := withRef stx do
  evalWidthSuffix (← getAffixedSuffix stx)

/-- Evaluate the `(srcWidth, dstWidth)` suffix of an extending move (`movs*`, `movz*`). -/
def evalExtWidthSuffix : String → TermElabM (Width × Width)
  | "bw"        => return (.W8,  .W16)
  | "bl"        => return (.W8,  .W32)
  | "bq"        => return (.W8,  .W64)
  | "wl"        => return (.W16, .W32)
  | "wq"        => return (.W16, .W64)
  | "lq" | "xd" => return (.W32, .W64)
  | sfx         => throwError "invalid extension width suffix '{sfx}'"

/-- Evaluate the condition code of a `CondCode` suffix string (`o`, `no`, `z`, `e`, ...). -/
def evalCondCode? : String → Option CondCode
  | "o"                 => some .o
  | "no"                => some .no
  | "z"  | "e"          => some .z
  | "nz" | "ne"         => some .nz
  | "b"  | "c"  | "nae" => some .b
  | "ae" | "nc" | "nb"  => some .ae
  | "a"  | "nbe"        => some .a
  | "be" | "na"         => some .be
  | "s"                 => some .s
  | "ns"                => some .ns
  | "p"  | "pe"         => some .p
  | "np" | "po"         => some .np
  | "l"  | "nge"        => some .l
  | "ge" | "nl"         => some .ge
  | "le" | "ng"         => some .le
  | "g"  | "nle"        => some .g
  | _                   => none

/-- Evaluate the condition-code suffix of a mnemonic (`set<cc>`, `j<cc>`). -/
def evalCondCodeSuffix (stx : Syntax) : TermElabM CondCode := withRef stx do
  let sfx ← getAffixedSuffix stx
  let some cc := evalCondCode? sfx | throwError "invalid condition code '{sfx}'"
  return cc

/-- Evaluate the condition-code and optional width suffix of a `cmov<cc>{w,l,q}` mnemonic. -/
def evalCmovSuffix (stx : Syntax) : TermElabM (CondCode × Option Width) := withRef stx do
  let sfx ← getAffixedSuffix stx
  if let some cc := evalCondCode? sfx then
    return (cc, none)
  let some cc := evalCondCode? (sfx.dropEnd 1).toString
    | throwError "invalid condition code '{sfx}'"
  let w? ← evalWidthSuffix (sfx.takeEnd 1).toString
  return (cc, w?)

/-- The `Operation` constructor for the stem of an `x64_bin_op`. -/
def elabBinOp : String → TermElabM Expr
  | "add"            => pure (mkConst ``Operation.add)
  | "adc"            => pure (mkConst ``Operation.adc)
  | "sub"            => pure (mkConst ``Operation.sub)
  | "sbb"            => pure (mkConst ``Operation.sbb)
  | "mov" | "movabs" => pure (mkConst ``Operation.mov)
  | "xor"            => pure (mkConst ``Operation.xor)
  | "and"            => pure (mkConst ``Operation.and)
  | "or"             => pure (mkConst ``Operation.or)
  | "cmp"            => pure (mkConst ``Operation.cmp)
  | "test"           => pure (mkConst ``Operation.test)
  | "bt"             => pure (mkConst ``Operation.bt)
  | "bts"            => pure (mkConst ``Operation.bts)
  | "btr"            => pure (mkConst ``Operation.btr)
  | "btc"            => pure (mkConst ``Operation.btc)
  | stem             => throwError "invalid binary instruction mnemonic '{stem}'"

/-- The `Operation` constructor for the stem of an `x64_rm_reg_op`. -/
def elabRmRegOp : String → TermElabM Expr
  | "adcx"   => pure (mkConst ``Operation.adcx)
  | "adox"   => pure (mkConst ``Operation.adox)
  | "tzcnt"  => pure (mkConst ``Operation.tzcnt)
  | "lzcnt"  => pure (mkConst ``Operation.lzcnt)
  | "bsf"    => pure (mkConst ``Operation.bsf)
  | "bsr"    => pure (mkConst ``Operation.bsr)
  | "popcnt" => pure (mkConst ``Operation.popcnt)
  | stem     => throwError "invalid carry-chain or bit-scan mnemonic '{stem}'"

/-- The `Operation` constructor for the stem of an `x64_reg_rm_op`. -/
def elabRegRmOp : String → TermElabM Expr
  | "xadd"    => pure (mkConst ``Operation.xadd)
  | "cmpxchg" => pure (mkConst ``Operation.cmpxchg)
  | stem      => throwError "invalid exchanging mnemonic '{stem}'"

/-- The `Operation` constructor for the stem of an `x64_unary_op`. -/
def elabUnaryOp : String → TermElabM Expr
  | "mul" => pure (mkConst ``Operation.mul)
  | "div" => pure (mkConst ``Operation.div)
  | "idiv" => pure (mkConst ``Operation.idiv)
  | "neg" => pure (mkConst ``Operation.neg)
  | "dec" => pure (mkConst ``Operation.dec)
  | "inc" => pure (mkConst ``Operation.inc)
  | "not" => pure (mkConst ``Operation.not)
  | stem  => throwError "invalid unary instruction mnemonic '{stem}'"

/-- The `Operation` constructor for the stem of an `x64_ext_mov_op`. -/
def elabExtMovOp : String → TermElabM Expr
  | "movs" => pure (mkConst ``Operation.movsx)
  | "movz" => pure (mkConst ``Operation.movzx)
  | stem   => throwError "invalid extending move mnemonic '{stem}'"

/-- The `AvxOperation` constructor of an `x64_avx_op`. -/
def elabAvxOp (stx : TSyntax `x64_avx_op) : X64ElabM Expr := withRef stx do
  match stx with
  | `(x64_avx_op| movdqu)      => pure (mkConst ``AvxOperation.movdqu)
  | `(x64_avx_op| movdqa)      => pure (mkConst ``AvxOperation.movdqa)
  | `(x64_avx_op| movss)       => mkXmmOp ``AvxOperation.movss
  | `(x64_avx_op| movsd)       => mkXmmOp ``AvxOperation.movsd
  | `(x64_avx_op| paddd)       => pure (mkConst ``AvxOperation.paddd)
  | `(x64_avx_op| pand)        => pure (mkConst ``AvxOperation.pand)
  | `(x64_avx_op| pandn)       => pure (mkConst ``AvxOperation.pandn)
  | `(x64_avx_op| por)         => pure (mkConst ``AvxOperation.por)
  | `(x64_avx_op| pxor)        => pure (mkConst ``AvxOperation.pxor)
  | `(x64_avx_op| pshufb)      => pure (mkConst ``AvxOperation.pshufb)
  | `(x64_avx_op| sha256msg1)  => mkXmmOp ``AvxOperation.sha256msg1
  | `(x64_avx_op| sha256msg2)  => mkXmmOp ``AvxOperation.sha256msg2
  | _ =>
    let (stem, sfx) ← splitSuffixed stx
    match stem, sfx with
    | "movu",    "ps"                  => pure (mkConst ``AvxOperation.movups)
    | "vmovu",   "ps"                  => pure (mkConst ``AvxOperation.vmovups)
    | "mova",    "ps"                  => pure (mkConst ``AvxOperation.movaps)
    | "mova",    "pd"                  => pure (mkConst ``AvxOperation.movapd)
    | "vmova",   "ps"                  => pure (mkConst ``AvxOperation.vmovaps)
    | "vmovdqa", "32" => pure (mkConst ``AvxOperation.vmovdqa32)
    | "vmovdqa", "" | "vmovdqa", "64" => pure (mkConst ``AvxOperation.vmovdqa)
    | "vmovdqu", "32" => pure (mkConst ``AvxOperation.vmovdqu32)
    | "vmovdqu", "" | "vmovdqu", "8" | "vmovdqu", "16" | "vmovdqu", "64" =>
      pure (mkConst ``AvxOperation.vmovdqu)
    | "add",     "ps"                  => pure (mkConst ``AvxOperation.addps)
    | "sub",     "ps"                  => pure (mkConst ``AvxOperation.subps)
    | "and",   "ps"                      => pure (mkConst ``AvxOperation.andps)
    | "and",   "pd"                      => pure (mkConst ``AvxOperation.andpd)
    | "andn",  "ps"                      => pure (mkConst ``AvxOperation.andnps)
    | "andn",  "pd"                      => pure (mkConst ``AvxOperation.andnpd)
    | "or",    "ps"                      => pure (mkConst ``AvxOperation.orps)
    | "or",    "pd"                      => pure (mkConst ``AvxOperation.orpd)
    | "xor",   "ps"                      => pure (mkConst ``AvxOperation.xorps)
    | "xor",   "pd"                      => pure (mkConst ``AvxOperation.xorpd)
    | _, _                             => throwError "invalid AVX mnemonic"

/-- The `AvxOperation` constructor of an `x64_sse_scalar_op`. -/
def elabSseScalarOp (stx : TSyntax `x64_sse_scalar_op) : TermElabM Name := withRef stx do
  match stx with
  | `(x64_sse_scalar_op| cvtss2sd) => pure ``AvxOperation.cvtss2sd
  | `(x64_sse_scalar_op| cvtsd2ss) => pure ``AvxOperation.cvtsd2ss
  | _ =>
    let (stem, sfx) ← splitSuffixed stx
    match stem, sfx with
    | "add",   "ss" => pure ``AvxOperation.addss
    | "add",   "sd" => pure ``AvxOperation.addsd
    | "sub",   "ss" => pure ``AvxOperation.subss
    | "sub",   "sd" => pure ``AvxOperation.subsd
    | "mul",   "ss" => pure ``AvxOperation.mulss
    | "mul",   "sd" => pure ``AvxOperation.mulsd
    | "div",   "ss" => pure ``AvxOperation.divss
    | "div",   "sd" => pure ``AvxOperation.divsd
    | "sqrt",  "ss" => pure ``AvxOperation.sqrtss
    | "sqrt",  "sd" => pure ``AvxOperation.sqrtsd
    | "min",   "ss" => pure ``AvxOperation.minss
    | "min",   "sd" => pure ``AvxOperation.minsd
    | "max",   "ss" => pure ``AvxOperation.maxss
    | "max",   "sd" => pure ``AvxOperation.maxsd
    | "ucomi", "ss" => pure ``AvxOperation.ucomiss
    | "ucomi", "sd" => pure ``AvxOperation.ucomisd
    | "comi",  "ss" => pure ``AvxOperation.comiss
    | "comi",  "sd" => pure ``AvxOperation.comisd
    | _, _          => throwError "invalid SSE scalar mnemonic"

/-- The `AvxOperation` constructor of an `x64_fma_op`. -/
def elabFmaOp (stx : TSyntax `x64_fma_op) : TermElabM Name := withRef stx do
  let (stem, sfx) ← splitSuffixed stx
  match stem ++ sfx with
  | "vfmadd132ss"  => pure ``AvxOperation.vfmadd132ss
  | "vfmadd132sd"  => pure ``AvxOperation.vfmadd132sd
  | "vfmadd213ss"  => pure ``AvxOperation.vfmadd213ss
  | "vfmadd213sd"  => pure ``AvxOperation.vfmadd213sd
  | "vfmadd231ss"  => pure ``AvxOperation.vfmadd231ss
  | "vfmadd231sd"  => pure ``AvxOperation.vfmadd231sd
  | "vfmsub132ss"  => pure ``AvxOperation.vfmsub132ss
  | "vfmsub132sd"  => pure ``AvxOperation.vfmsub132sd
  | "vfmsub213ss"  => pure ``AvxOperation.vfmsub213ss
  | "vfmsub213sd"  => pure ``AvxOperation.vfmsub213sd
  | "vfmsub231ss"  => pure ``AvxOperation.vfmsub231ss
  | "vfmsub231sd"  => pure ``AvxOperation.vfmsub231sd
  | "vfnmadd132ss" => pure ``AvxOperation.vfnmadd132ss
  | "vfnmadd132sd" => pure ``AvxOperation.vfnmadd132sd
  | "vfnmadd213ss" => pure ``AvxOperation.vfnmadd213ss
  | "vfnmadd213sd" => pure ``AvxOperation.vfnmadd213sd
  | "vfnmadd231ss" => pure ``AvxOperation.vfnmadd231ss
  | "vfnmadd231sd" => pure ``AvxOperation.vfnmadd231sd
  | "vfnmsub132ss" => pure ``AvxOperation.vfnmsub132ss
  | "vfnmsub132sd" => pure ``AvxOperation.vfnmsub132sd
  | "vfnmsub213ss" => pure ``AvxOperation.vfnmsub213ss
  | "vfnmsub213sd" => pure ``AvxOperation.vfnmsub213sd
  | "vfnmsub231ss" => pure ``AvxOperation.vfnmsub231ss
  | "vfnmsub231sd" => pure ``AvxOperation.vfnmsub231sd
  | _              => throwError "invalid FMA mnemonic"

/-- The `Operation` constructor for the stem of an `x64_bmi2_shift_op`. -/
def elabBmi2ShiftOp : String → TermElabM Expr
  | "shlx" => pure (mkConst ``Operation.shlx)
  | "shrx" => pure (mkConst ``Operation.shrx)
  | "sarx" => pure (mkConst ``Operation.sarx)
  | stem   => throwError "invalid BMI2 shift mnemonic '{stem}'"

/-- The `AvxOperation` constructor of an `x64_avx_imm_op`. -/
def elabAvxImmOp (stx : TSyntax `x64_avx_imm_op) : TermElabM Expr := withRef stx do
  match stx with
  | `(x64_avx_imm_op| pshufd)  => pure (mkConst ``AvxOperation.pshufd)
  | `(x64_avx_imm_op| palignr) => pure (mkConst ``AvxOperation.palignr)
  | `(x64_avx_imm_op| pblendw) => pure (mkConst ``AvxOperation.pblendw)
  | `(x64_avx_imm_op| vprord)  => pure (mkConst ``AvxOperation.vprord)
  | `(x64_avx_imm_op| vpsrld)  => pure (mkConst ``AvxOperation.vpsrld)
  | _                          => throwError "invalid AVX immediate mnemonic"

/-- The `AvxOperation` constructor of an `x64_avx3_op`. -/
def elabAvx3Op (stx : TSyntax `x64_avx3_op) : TermElabM Expr := withRef stx do
  match stx with
  | `(x64_avx3_op| vpaddd)   => pure (mkConst ``AvxOperation.vpaddd)
  | `(x64_avx3_op| vpshufb)  => pure (mkConst ``AvxOperation.vpshufb)
  | `(x64_avx3_op| vpermi2q) => pure (mkConst ``AvxOperation.vpermi2q)
  | `(x64_avx3_op| vpermi2d) => pure (mkConst ``AvxOperation.vpermi2d)
  | _                        => throwError "invalid AVX 3-operand mnemonic"

/-- The `AvxOperation` constructor of an `x64_avx3_imm_op`. -/
def elabAvx3ImmOp (stx : TSyntax `x64_avx3_imm_op) : TermElabM Expr := withRef stx do
  match stx with
  | `(x64_avx3_imm_op| vpternlogd) => pure (mkConst ``AvxOperation.vpternlogd)
  | `(x64_avx3_imm_op| vshufps)    => pure (mkConst ``AvxOperation.vshufps)
  | _                              => throwError "invalid AVX 3-operand immediate mnemonic"

/-- Elaborate the destination and the two sources of a 3-operand `AvxOperation` into its arguments
    `#[dst, src1, src2]`. In a mixed-width instruction the second source has width `src2Width?`. -/
def elabAvx3Operands (src2 src1 dst : TSyntax `x64_avx_operand)
    (src2Width? : Option AvxWidth := none) : X64ElabM (Array Expr) := do
  let src2 ← match src2Width? with
    | some w => withAvxOperandWidth w (elabAvxRegOrMem src2)
    | none => elabAvxRegOrMem src2
  let src1 ← elabAvxRegOrMem src1
  let dst ← elabAvxRegOrMem dst
  return #[dst, src1, src2]

/-- Apply `mk`, the constructor of a 3-operand `AvxOperation` taking an immediate, to its operands. -/
def mkAvx3ImmOp (mk : Expr) (imm : TSyntax `x64_imm) (src2 src1 dst : TSyntax `x64_avx_operand)
    (src2Width? : Option AvxWidth := none) : X64ElabM Expr := do
  let imm ← elabImm imm
  mkAppWidth mk ((← elabAvx3Operands src2 src1 dst src2Width?).push imm)

/-- The scalar transfer width of `movd`/`vmovd` (`.W32`) or `movq`/`vmovq` (`.W64`), and whether
    the mnemonic is the VEX one. -/
def evalMovGpOp (stx : TSyntax `x64_mov_gp_op) : TermElabM (Width × Bool) := withRef stx do
  match stx with
  | `(x64_mov_gp_op| movd)  => pure (.W32, false)
  | `(x64_mov_gp_op| movq)  => pure (.W64, false)
  | `(x64_mov_gp_op| vmovd) => pure (.W32, true)
  | `(x64_mov_gp_op| vmovq) => pure (.W64, true)
  | _                       => throwError "invalid scalar move mnemonic"

/-- The `Operation` constructor for the stem of an `x64_shift_op`. -/
def elabShiftOp : String → TermElabM Expr
  | "shl" | "sal" => pure (mkConst ``Operation.shl)
  | "shr"         => pure (mkConst ``Operation.shr)
  | "sar"         => pure (mkConst ``Operation.sar)
  | "rol"         => pure (mkConst ``Operation.rol)
  | "ror"         => pure (mkConst ``Operation.ror)
  | "rcl"         => pure (mkConst ``Operation.rcl)
  | "rcr"         => pure (mkConst ``Operation.rcr)
  | stem          => throwError "invalid shift/rotate mnemonic '{stem}'"

/-- The `Operation` constructor for the stem of an `x64_shd_op`. -/
def elabShdOp : String → TermElabM Expr
  | "shld" => pure (mkConst ``Operation.shld)
  | "shrd" => pure (mkConst ``Operation.shrd)
  | stem   => throwError "invalid double-precision shift mnemonic '{stem}'"

/-- The instruction an accumulator sign extension mnemonic names. -/
def evalAccExtOp (stx : TSyntax `x64_acc_ext_op) : TermElabM Instr := withRef stx do
  match stx with
  | `(x64_acc_ext_op| cbtw) | `(x64_acc_ext_op| cbw)  => pure (.regular .W64 .W16 .cbw false)
  | `(x64_acc_ext_op| cwtl) | `(x64_acc_ext_op| cwde) => pure (.regular .W64 .W32 .cbw false)
  | `(x64_acc_ext_op| cltq) | `(x64_acc_ext_op| cdqe) => pure (.regular .W64 .W64 .cbw false)
  | `(x64_acc_ext_op| cwtd) | `(x64_acc_ext_op| cwd)  => pure (.regular .W64 .W16 .cwd false)
  | `(x64_acc_ext_op| cltd) | `(x64_acc_ext_op| cdq)  => pure (.regular .W64 .W32 .cwd false)
  | `(x64_acc_ext_op| cqto) | `(x64_acc_ext_op| cqo)  => pure (.regular .W64 .W64 .cwd false)
  | _ => throwError "invalid accumulator sign extension mnemonic"

def evalPrefetchOp (stx : TSyntax `x64_prefetch_op) : TermElabM PrefetchLevel := withRef stx do
  match stx with
  | `(x64_prefetch_op| prefetcht0)  => pure .t0
  | `(x64_prefetch_op| prefetcht1)  => pure .t1
  | `(x64_prefetch_op| prefetcht2)  => pure .t2
  | `(x64_prefetch_op| prefetchnta) => pure .nta
  | _                               => throwError "invalid prefetch mnemonic"

-- ============================================================================
-- Instruction Elaboration
-- ============================================================================

/-- Elaborate an `x64_instr` syntax node into a `Lean.Expr` of type `Instr`, leaving its address width a
    metavariable if nothing determines it (see `elabInstr`). Each arm extracts any mnemonic stem and
    width suffix upfront (passing the width to `mkRegularInstr`), so that each mnemonic is split at
    most once and any operand disagreeing with the suffix is reported against it. -/
private partial def elabInstrCore (stx : TSyntax `x64_instr) : TermElabM Expr := withRef stx do
  match stx with
  | `(x64_instr| lock $i:x64_instr) =>
    let e ← elabInstrCore i
    unless e.isAppOfArity ``Instr.regular 4 do
      throwErrorAt i "lock applies to general-purpose instructions"
    -- A doubled `lock` is not a form this grammar accepts.
    if e.appArg! == toExpr true then throwError "invalid instruction syntax"
    return mkApp e.appFn! (toExpr true)
  | `(x64_instr| notrack $i:x64_instr) =>
    let e ← elabInstrCore i
    let_expr Instr.regular aw w op lock := e | throwErrorAt i "notrack applies to jmp and call"
    unless op.isAppOfArity ``Operation.jmp 3 || op.isAppOfArity ``Operation.call 3 do
      throwErrorAt i "notrack applies to jmp and call"
    -- As in GNU `as`, the prefix is only for indirect branches.
    if (op.getArg! 1).isAppOf ``RelRegOrMem.rel then
      throwErrorAt i "notrack applies to indirect jmp and call"
    -- `notrack` is the DS segment-override byte (3EH), so it cannot be combined with another segment
    -- override (SDM Vol. 2A, 2.1.1: one prefix from each group).
    let target ← instantiateMVars (op.getArg! 1)
    if target.isAppOfArity ``RelRegOrMem.mem 1 then
      let_expr AddrExpr.mk _ _ _ seg := target.appArg! | pure ()
      if seg.isAppOf ``Option.some then
        throwErrorAt i "notrack cannot be combined with a segment override"
    return mkApp4 (mkConst ``Instr.regular) aw w (mkApp op.appFn! (toExpr true)) lock
  | `(x64_instr| addr32 $i:x64_instr) =>
    let e ← elabInstrCore i
    unless ← isDefEq (e.getArg! 0) (toExpr Width.W32) do throwError "addr32 with 64-bit addressing"
    instantiateMVars e
  | `(x64_instr| {disp8} nopl $m:x64_mem) => elabMultiByteNop 1 false m
  | `(x64_instr| {disp8} nopw $m:x64_mem) => elabMultiByteNop 1 true m
  | `(x64_instr| {disp32} nopl $m:x64_mem) => elabMultiByteNop 4 false m
  | `(x64_instr| {disp32} nopw $m:x64_mem) => elabMultiByteNop 4 true m
  | `(x64_instr| $_:x64_disp_size $i:x64_instr) => elabInstrCore i
  | `(x64_instr| .align $align:num $[, $pad?:num]?) =>
    mkClosedInstr (.nopalign (getAsmNat align) (pad?.map getAsmNat))
  | `(x64_instr| $op:x64_bin_op $src:x64_operand, $dst:x64_operand) =>
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← elabBinOp stem
      let src ← elabOperand src
      let dst ← elabRegOrMemOperand dst
      mkAppWidth mk #[dst, src]
  | `(x64_instr| $op:x64_rm_reg_op $src:x64_operand, $dst:x64_reg) =>
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← elabRmRegOp stem
      let src ← elabRegOrMemOperand src
      let dst ← elabReg dst
      mkAppWidth mk #[dst, src]
  | `(x64_instr| $op:x64_cmov_op $src:x64_operand, $dst:x64_reg) =>
    let (cc, width?) ← evalCmovSuffix op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.cmovcc
      let src ← elabRegOrMemOperand src
      let dst ← elabReg dst
      mkAppWidth mk #[toExpr cc, dst, src]
  | `(x64_instr| $op:x64_unary_op $dst:x64_operand) =>
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← elabUnaryOp stem
      let dst ← elabRegOrMemOperand dst
      mkAppWidth mk #[dst]
  | `(x64_instr| $op:x64_set_op $dst:x64_operand) =>
    mkRegularInstr (width? := some .W8) do
      let mk := mkConst ``Operation.setcc
      let cc ← evalCondCodeSuffix op
      let dst ← elabRegOrMemOperand dst
      mkAppWidth mk #[toExpr cc, dst]
  | `(x64_instr| $op:x64_imul_op $src:x64_operand) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.imul1
      let src ← elabRegOrMemOperand src
      mkAppWidth mk #[src]
  | `(x64_instr| $op:x64_imul_op $src:x64_operand, $dst:x64_operand) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.imul
      let src ← elabOperand src
      let dst ← elabRegOrMemOperand dst
      let noDst ← mkNone (← mkAppWidth (mkConst ``RegOrMem))
      mkAppWidth mk #[noDst, dst, src]
  | `(x64_instr| $op:x64_imul_op $src1:x64_operand, $src2:x64_operand, $dst:x64_reg) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.imul
      let src1 ← elabOperand src1
      let src2 ← elabRegOrMemOperand src2
      let dst ← mkAppWidth (mkConst ``RegOrMem.reg) #[← elabReg dst]
      let dst ← mkSome (← mkAppWidth (mkConst ``RegOrMem)) dst
      mkAppWidth mk #[dst, src2, src1]
  | `(x64_instr| $op:x64_mulx_op $src:x64_operand, $lo:x64_reg, $hi:x64_reg) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.mulx
      let src ← elabRegOrMemOperand src
      let lo ← elabReg lo
      let hi ← elabReg hi
      mkAppWidth mk #[hi, lo, src]
  | `(x64_instr| movsx $src:x64_reg, $dst:x64_reg) =>
    mkRegularInstr do
      let mk := mkConst ``Operation.movsx
      let dst ← mkAppWidth (mkConst ``RegOrMem.reg) #[← elabReg dst]
      let (src, wSrc) ← withOperandWidthUnderCurrent do mkAppWidth (mkConst ``RegOrMem.reg) #[← elabReg src]
      mkAppWidth mk #[wSrc, dst, src]
  | `(x64_instr| movzx $src:x64_reg, $dst:x64_reg) =>
    mkRegularInstr do
      let mk := mkConst ``Operation.movzx
      let dst ← mkAppWidth (mkConst ``RegOrMem.reg) #[← elabReg dst]
      let (src, wSrc) ← withOperandWidthUnderCurrent do mkAppWidth (mkConst ``RegOrMem.reg) #[← elabReg src]
      mkAppWidth mk #[wSrc, dst, src]
  | `(x64_instr| $op:x64_ext_mov_op $src:x64_operand, $dst:x64_reg) =>
    let (stem, sfx) ← splitSuffixed op
    let (wSrc, wDst) ← withRef op <| evalExtWidthSuffix sfx
    mkRegularInstr (width? := some wDst) do
      let mk ← withRef op <| elabExtMovOp stem
      let dst ← mkAppWidth (mkConst ``RegOrMem.reg) #[← elabReg dst]
      let (src, _) ← withOperandWidth (some wSrc) (elabRegOrMemOperand src)
      mkAppWidth mk #[toExpr wSrc, dst, src]
  | `(x64_instr| $op:x64_lea_op $m:x64_mem, $dst:x64_reg) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.lea
      let src ← elabMem m
      let dst ← elabReg dst
      mkAppWidth mk #[dst, src]
  | `(x64_instr| $op:x64_avx_op $src:x64_avx_operand, $dst:x64_avx_operand) =>
    mkAvxInstr do
      let mk ← elabAvxOp op
      let src ← elabAvxRegOrMem src
      let dst ← elabAvxRegOrMem dst
      mkAppWidth mk #[dst, src]
  | `(x64_instr| $op:x64_sse_scalar_op $src:x64_avx_operand, $dst:x64_avx_reg) =>
    mkAvxInstr (width? := some .W128) do
      let mk ← elabSseScalarOp op
      let src ← elabAvxRegOrMem src
      let dst ← elabAvxReg dst
      mkAppWidth (mkConst mk) #[dst, src]
  | `(x64_instr| $op:x64_cvtsi2s_op $src:x64_operand, $dst:x64_avx_reg) =>
    let (stem, sfx) ← splitSuffixed op
    let n? ← withRef op <| evalWidthSuffix sfx
    mkAvxInstr (width? := some .W128) do
      let (src, n) ← withOperandWidth n? (elabRegOrMemOperand src)
      if n.isMVar then throwErrorAt op "could not infer operand width"
      let dst ← elabAvxReg dst
      let mk := if stem == "cvtsi2ss" then ``AvxOperation.cvtsi2ss else ``AvxOperation.cvtsi2sd
      mkAppWidth (mkConst mk) #[n, dst, src]
  | `(x64_instr| $op:x64_cvtts2si_op $src:x64_avx_operand, $dst:x64_reg) =>
    let (stem, sfx) ← splitSuffixed op
    let n? ← withRef op <| evalWidthSuffix sfx
    mkAvxInstr (width? := some .W128) do
      let src ← elabAvxRegOrMem src
      let (dst, n) ← withOperandWidth n? (elabReg dst)
      let mk := if stem == "cvttss2si" then ``AvxOperation.cvttss2si else ``AvxOperation.cvttsd2si
      mkAppWidth (mkConst mk) #[n, dst, src]
  | `(x64_instr| $op:x64_fma_op $src3:x64_avx_operand, $src2:x64_avx_reg, $dst:x64_avx_reg) =>
    mkAvxInstr (width? := some .W128) do
      let mk ← elabFmaOp op
      let src3 ← elabAvxRegOrMem src3
      let src2 ← elabAvxReg src2
      let dst ← elabAvxReg dst
      mkAppWidth (mkConst mk) #[dst, src2, src3]
  | `(x64_instr| sha256rnds2 $src:x64_avx_operand, $dst:x64_avx_operand) =>
    mkAvxInstr do
      let mk ← mkXmmOp ``AvxOperation.sha256rnds2
      let src ← elabAvxRegOrMem src
      let dst ← elabAvxRegOrMem dst
      mkAppWidth mk #[dst, src]
  | `(x64_instr| sha256rnds2 $r0:x64_avx_reg, $src:x64_avx_operand, $dst:x64_avx_operand) =>
    unless (← evalAvxReg r0) == ⟨.W128, .xmm .mm0⟩ do
      throwErrorAt r0 "the implicit operand of sha256rnds2 is %xmm0"
    mkAvxInstr do
      let mk ← mkXmmOp ``AvxOperation.sha256rnds2
      let src ← elabAvxRegOrMem src
      let dst ← elabAvxRegOrMem dst
      mkAppWidth mk #[dst, src]
  | `(x64_instr| $op:x64_avx3_op $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_operand) =>
    mkAvxInstr do
      let mk ← elabAvx3Op op
      mkAppWidth mk (← elabAvx3Operands src2 src1 dst)
  | `(x64_instr| $op:x64_avx_imm_op $imm:x64_imm, $src:x64_avx_operand, $dst:x64_avx_operand) =>
    mkAvxInstr do
      let mk ← elabAvxImmOp op
      let imm ← elabImm imm
      let src ← elabAvxRegOrMem src
      let dst ← elabAvxRegOrMem dst
      mkAppWidth mk #[dst, src, imm]
  | `(x64_instr| vinserti64x4 $imm:x64_imm, $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_operand) =>
    mkAvxInstr (width? := some .W512) do
      mkAvx3ImmOp (mkConst ``AvxOperation.vinserti64x4) imm src2 src1 dst (src2Width? := some .W256)
  | `(x64_instr| $op:x64_avx3_imm_op $imm:x64_imm, $src2:x64_avx_operand, $src1:x64_avx_operand, $dst:x64_avx_operand) =>
    mkAvxInstr do
      mkAvx3ImmOp (← elabAvx3ImmOp op) imm src2 src1 dst
  | `(x64_instr| $op:x64_mov_gp_op $src:x64_avx_reg, $dst:x64_avx_reg) =>
    let (n, vex) ← evalMovGpOp op
    if n != .W64 then throwErrorAt op "{if vex then "v" else ""}movd takes no two xmm operands"
    mkAvxInstr (width? := some .W128) do
      let src ← elabAvxReg src
      let dst ← elabAvxReg dst
      mkAppWidth (mkConst (if vex then ``AvxOperation.vmovq else ``AvxOperation.movq)) #[dst, src]
  | `(x64_instr| $op:x64_mov_gp_op $src:x64_avx_reg, $dst:x64_operand) =>
    let (n, vex) ← evalMovGpOp op
    mkAvxInstr (width? := some .W128) do
      let src ← elabAvxReg src
      let (dst, _) ← withOperandWidth (some n) (elabRegOrMemOperand dst)
      mkAppWidth (mkConst (if vex then ``AvxOperation.vmovOut else ``AvxOperation.movOut))
        #[toExpr n, dst, src]
  | `(x64_instr| $op:x64_mov_gp_op $src:x64_operand, $dst:x64_avx_reg) =>
    let (n, vex) ← evalMovGpOp op
    mkAvxInstr (width? := some .W128) do
      let (src, _) ← withOperandWidth (some n) (elabRegOrMemOperand src)
      let dst ← elabAvxReg dst
      mkAppWidth (mkConst (if vex then ``AvxOperation.vmovIn else ``AvxOperation.movIn))
        #[toExpr n, dst, src]
  | `(x64_instr| vzeroupper) =>
    pure (toExpr (Instr.avx .W64 .W128 .vzeroupper))
  | `(x64_instr| $op:x64_xchg_op $op1:x64_operand, $op2:x64_operand) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.xchg
      if let `(x64_operand| $r1:x64_reg) := op1 then
        let src ← elabReg r1
        let dst ← elabRegOrMemOperand op2
        mkAppWidth mk #[dst, src]
      else if let `(x64_operand| $r2:x64_reg) := op2 then
        let dst ← elabRegOrMemOperand op1
        let src ← elabReg r2
        mkAppWidth mk #[dst, src]
      else
        throwError "expected at least one register operand for xchg"
  | `(x64_instr| $op:x64_reg_rm_op $src:x64_reg, $dst:x64_operand) =>
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← elabRegRmOp stem
      let src ← elabReg src
      let dst ← elabRegOrMemOperand dst
      mkAppWidth mk #[dst, src]
  | `(x64_instr| cmpxchg16b $m:x64_mem) =>
    mkRegularInstr (width? := some .W64) do
      let dst ← elabMem m
      mkAppWidth (mkConst ``Operation.cmpxchg16b) #[dst]
  | `(x64_instr| $op:x64_rorx_op $imm:x64_operand, $src:x64_operand, $dst:x64_reg) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.rorx
      let imm ← elabImmOperand imm
      let src ← elabRegOrMemOperand src
      let dst ← elabReg dst
      mkAppWidth mk #[dst, src, imm]
  | `(x64_instr| $op:x64_bmi2_shift_op $cnt:x64_reg, $src:x64_operand, $dst:x64_reg) =>
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← elabBmi2ShiftOp stem
      let cnt ← elabReg cnt
      let src ← elabRegOrMemOperand src
      let dst ← elabReg dst
      mkAppWidth mk #[dst, src, cnt]
  | `(x64_instr| $op:x64_shift_op $dst:x64_operand) =>
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← elabShiftOp stem
      let dst ← elabRegOrMemOperand dst
      mkAppWidth mk #[dst, toExpr (ShiftCountExpr.imm8 (.int64 1))]
  | `(x64_instr| $op:x64_shift_op $cnt:x64_shift_count, $dst:x64_operand) =>
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← elabShiftOp stem
      let cnt ← elabShiftCount cnt
      let dst ← elabRegOrMemOperand dst
      mkAppWidth mk #[dst, cnt]
  | `(x64_instr| $op:x64_shd_op $cnt:x64_shift_count, $src:x64_reg, $dst:x64_operand) =>
    let (stem, width?) ← splitWidthSuffixed op
    mkRegularInstr (width? := width?) do
      let mk ← elabShdOp stem
      let cnt ← elabShiftCount cnt
      let src ← elabReg src
      let dst ← elabRegOrMemOperand dst
      mkAppWidth mk #[dst, src, cnt]
  | `(x64_instr| $op:x64_bswap_op $dst:x64_reg) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) do
      let mk := mkConst ``Operation.bswap
      let dst ← elabReg dst
      mkAppWidth mk #[dst]
  | `(x64_instr| $op:x64_push_op $src:x64_operand) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) (ifUndetermined := some .W64) do
      let mk := mkConst ``Operation.push
      let src ← elabOperand src
      mkAppWidth mk #[src]
  | `(x64_instr| $op:x64_pop_op $dst:x64_operand) =>
    let width? ← evalSuffixWidth? op
    mkRegularInstr (width? := width?) (ifUndetermined := some .W64) do
      let mk := mkConst ``Operation.pop
      let dst ← elabRegOrMemOperand dst
      mkAppWidth mk #[dst]
  | `(x64_instr| leave) | `(x64_instr| leaveq) =>
    mkClosedInstr .leave
  | `(x64_instr| leavew) =>
    pure (mkApp4 (mkConst ``Instr.regular) (← mkFreshExprMVar (mkConst ``Width)) (toExpr Width.W16)
      (toExpr (Operation.leave (w := .W16))) (toExpr false))
  | `(x64_instr| $op:x64_string_op) => elabStringInstr op false
  | `(x64_instr| rep $op:x64_string_op) => elabStringInstr op true
  | `(x64_instr| $op:x64_acc_ext_op) => pure (toExpr (← evalAccExtOp op))
  | `(x64_instr| ret) | `(x64_instr| retq) =>
    mkClosedInstr .ret
  | `(x64_instr| cld) =>
    mkClosedInstr .cld
  | `(x64_instr| std) =>
    mkClosedInstr .std
  | `(x64_instr| ud2) =>
    mkClosedInstr .ud2
  | `(x64_instr| hlt) =>
    mkClosedInstr .hlt
  | `(x64_instr| endbr64) =>
    mkClosedInstr .endbr64
  | `(x64_instr| mfence) =>
    mkClosedInstr .mfence
  | `(x64_instr| call * $target:x64_reg_or_mem) | `(x64_instr| callq * $target:x64_reg_or_mem) =>
    mkRegularInstr (width? := some .W64) do
      let mk := mkConst ``Operation.call
      let target ← elabIndirectTarget target
      mkAppWidth mk #[target, toExpr false]
  | `(x64_instr| jmp * $target:x64_reg_or_mem) | `(x64_instr| jmpq * $target:x64_reg_or_mem) =>
    mkRegularInstr (width? := some .W64) do
      let mk := mkConst ``Operation.jmp
      let target ← elabIndirectTarget target
      mkAppWidth mk #[target, toExpr false]
  | `(x64_instr| call $target:x64_operand) | `(x64_instr| callq $target:x64_operand) =>
    mkRegularInstr (width? := some .W64) do
      let mk := mkConst ``Operation.call
      let target ← elabRelTarget target
      mkAppWidth mk #[target, toExpr false]
  | `(x64_instr| jmp $target:x64_operand) | `(x64_instr| jmpq $target:x64_operand) =>
    mkRegularInstr (width? := some .W64) do
      let mk := mkConst ``Operation.jmp
      let target ← elabRelTarget target
      mkAppWidth mk #[target, toExpr false]
  | `(x64_instr| nop) =>
    mkClosedInstr (.nop 1)
  | `(x64_instr| nop $sz:num) => mkClosedInstr (.nop (getAsmNat sz))
  | `(x64_instr| data16 nop) => mkClosedInstr (.nop 2)
  | `(x64_instr| nopl $m:x64_mem) => elabMultiByteNop 0 false m
  | `(x64_instr| nopw $m:x64_mem) => elabMultiByteNop 0 true m
  | `(x64_instr| $op:x64_prefetch_op $m:x64_mem) =>
    let hint ← evalPrefetchOp op
    mkRegularInstr (width? := some .W64) do
      let src ← elabMem m
      mkAppWidth (mkConst ``Operation.prefetch) #[toExpr hint, src]
  | `(x64_instr| jrcxz $lbl:x64_ident) => elabJrcxz .W64 lbl
  | `(x64_instr| jecxz $lbl:x64_ident) => elabJrcxz .W32 lbl
  | `(x64_instr| jcxz $lbl:x64_ident) => elabJrcxz .W16 lbl
  | `(x64_instr| $op:x64_jcc_op $lbl:x64_ident) =>
    mkRegularInstr (width? := some .W64) do
      let mk := mkConst ``Operation.jcc
      let cc ← evalCondCodeSuffix op
      let target ← elabIdent lbl
      mkAppWidth mk #[toExpr cc, target]
  | _ => throwError "invalid instruction syntax"
where
  /-- `jrcxz`/`jecxz`/`jcxz` fix the address width from the mnemonic and use a 64-bit operation
      width. -/
  elabJrcxz (aw : Width) (lbl : TSyntax `x64_ident) : TermElabM Expr := do
    let target ← elabIdent lbl
    pure (mkApp4 (mkConst ``Instr.regular) (toExpr aw) (toExpr Width.W64)
      (mkApp2 (mkConst ``Operation.jrcxz) (toExpr Width.W64) target) (toExpr false))
  /-- A string move or store, its width named by its suffix. -/
  elabStringInstr (op : TSyntax `x64_string_op) (rep : Bool) : TermElabM Expr := do
    let (stem, some w) ← splitWidthSuffixed op | throwErrorAt op "missing width suffix"
    let mk ← match stem with
      | "movs" => pure (mkConst ``Operation.movs)
      | "stos" => pure (mkConst ``Operation.stos)
      | _ => throwErrorAt op "invalid string instruction mnemonic '{stem}'"
    pure (mkApp4 (mkConst ``Instr.regular) (← mkFreshExprMVar (mkConst ``Width)) (toExpr w)
      (mkApp2 mk (toExpr w) (toExpr rep)) (toExpr false))
  /-- A 64-bit instruction without operands to infer widths from. -/
  mkClosedInstr (op : Operation .W64) : TermElabM Expr := do
    pure (mkApp4 (mkConst ``Instr.regular) (← mkFreshExprMVar (mkConst ``Width)) (toExpr Width.W64) (toExpr op)
      (toExpr false))
  /-- One of the SDM's recommended multi-byte NOPs (Vol. 2B, NOP), `0F 1F /0` addressing `0(%rax)` or
      `0(%rax,%rax,1)` with a `disp`-byte displacement and, for `nopw`, an operand-size prefix. -/
  elabMultiByteNop (disp : Nat) (nopw : Bool) (m : TSyntax `x64_mem) : TermElabM Expr := withRef m do
    let (a, aw) ← X64ElabM.run' (W := Width) do
      let a ← elabMem m
      return (a, (← get).addressWidth?.get!)
    let isAt (idx : Option AddrIndex) : MetaM Bool :=
      isDefEq a (toExpr ({ base := some (.reg .rax), idx } : AddrExpr))
    let indexed? ←
      if !(← isDefEq aw (toExpr Width.W64)) then pure none
      else if ← isAt none then pure (some false)
      else if ← isAt (some ⟨.rax, .W8⟩) then pure (some true)
      else pure none
    let len? := match disp, nopw, indexed? with
      | 0, false, some false => some 3
      | 1, false, some false => some 4
      | 1, false, some true  => some 5
      | 1, true,  some true  => some 6
      | 4, false, some false => some 7
      | 4, false, some true  => some 8
      | 4, true,  some true  => some 9
      | _, _, _ => none
    let some len := len? | throwError "not one of the SDM's recommended multi-byte NOPs"
    mkClosedInstr (.nop len)

/-- Elaborate an `x64_instr` syntax node into a `Lean.Expr` of type `Instr`. An instruction whose syntax
    does not determine its address width (string instructions, absolute addresses, no memory operand)
    has 64-bit addressing, or 32-bit with an `addr32` prefix. -/
def elabInstr (stx : TSyntax `x64_instr) : TermElabM Expr := do
  let e ← elabInstrCore stx
  let aw ← instantiateMVars (e.getArg! 0)
  if aw.isMVar then aw.mvarId!.assign (toExpr Width.W64)
  instantiateMVars e

-- ============================================================================
-- Directive & Program Elaboration
-- ============================================================================

/-- Elaborate an `x64_directive` syntax node into a `Lean.Expr` of type `Directive`. -/
def elabDirective (stx : TSyntax `x64_directive) : TermElabM Expr := withRef stx do
  let word (n : Nat) (c : TSyntax `x64_const) : TermElabM Expr := do
    return mkApp4 (mkConst ``Kraken.Directive.word) (mkConst ``Instr) (mkConst ``ConstExpr)
      (toExpr n) (← elabConstExpr c)
  match stx with
  | `(x64_directive| $lbl:x64_ident : $[;]?) =>
    return mkApp3 (mkConst ``Kraken.Directive.label) (mkConst ``Instr) (mkConst ``ConstExpr) (← elabIdent lbl)
  | `(x64_directive| $ins:x64_instr ;)
  | `(x64_directive| $ins:x64_instr) =>
    return mkApp3 (mkConst ``Kraken.Directive.instr) (mkConst ``Instr) (mkConst ``ConstExpr) (← elabInstr ins)
  | `(x64_directive| .short $c:x64_const $[;]?) => word 2 c
  | `(x64_directive| .long $c:x64_const $[;]?) => word 4 c
  | `(x64_directive| .quad $c:x64_const $[;]?) => word 8 c
  | `(x64_directive| ❰ $t ❱ $[;]?) =>
    elabAntiquot t (mkConst ``_root_.Directive)
  | _ => throwError "invalid assembly directive"

/-- Elaborate an `x64_prog` syntax node into a `Lean.Expr` of type `Program` (`List Directive`). -/
def elabProgram (stx : TSyntax `x64_prog) : TermElabM Expr := withRef stx do
  match stx with
  | `(x64_prog| $dirs:x64_directive*) =>
    let dirExprs ← dirs.mapM elabDirective
    mkListLit (mkConst ``_root_.Directive) dirExprs.toList
  | _ => throwError "invalid assembly program"

-- ============================================================================
-- Public String Parser/Elaborator & Macros
-- ============================================================================

/-- Parse and elaborate an X64 assembly string (with `# ...` line comments) into a `Lean.Expr`
    representing a Kraken `Program`. -/
public def elabX64 (s : String) : TermElabM Expr :=
  elabCategory `x64_prog elabProgram (replaceLineComments "#" s)

-- ============================================================================
-- Standalone Embeddings (`⸨instr|`, `⸨operand|`, `⸨mem|`, `⸨reg|`, `⸨const|`)
-- ============================================================================

/-- Elaborate a standalone operand-level embedding via `body`, against the expected type. When
    `widthIndexed`, the result is indexed by an operation width of type `W` (`Reg w`, `AvxReg w`,
    `Operand w`), determined by its registers, by the type of an antiquotation, or else by the expected
    type; if none of these determines it, elaboration fails. -/
def elabEmbedding (W : Type) [ToExpr W] (body : X64ElabM Expr) (expectedType? : Option Expr)
    (widthIndexed := true) : TermElabM Expr := do
  let w ← mkFreshExprMVar (toTypeExpr W)
  let e ← StateRefT'.run' body { operandWidth := w }
  let e ← ensureHasType expectedType? e
  if widthIndexed && (← instantiateMVars w).isMVar then
    throwError "could not infer operand width, consider adding a type ascription"
  instantiateMVars e

end

private unsafe def parseMetaImpl (input : String) : MetaM _root_.Program := do
  let expr ← (elabX64 input).run'
  evalExpr _root_.Program (mkConst ``_root_.Program) expr

/-- Parse an X64 assembly string (with `# ...` line comments) into a Kraken `Program` in `MetaM`. -/
@[implemented_by parseMetaImpl]
public protected opaque Meta.parse (input : String) : MetaM _root_.Program

/--
  Parse a Kraken X64 `Program` from a `String`.

  Safety conditions are:
   · Those of `getEnvironmentForElabModule`
     · Function is not called concurrently.
     · Kraken.X64.Parser.Elab is ABI compatible with the current Lean runtime
   · Those of `evalExpr`
     · `(mkConst ``_root_.Program) : Expr` reflects to `_root_.Program : Type`.
-/
private unsafe def parseImpl (input : String) : IO _root_.Program := do
  let env ← getEnvironmentForElabModule `Kraken.X64.Parser.Elab
  (Meta.parse input).run'.toIO' { fileName := "<input>", fileMap := default } { env }

/-- Parse an X64 assembly string (with `# ...` line comments) into a Kraken `Program`. -/
@[implemented_by parseImpl]
public opaque parse (input : String) : IO _root_.Program

end Kraken.X64.Parser
