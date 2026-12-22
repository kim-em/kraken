module

public import Kraken.AArch64.Syntax
meta import Kraken.AArch64.Syntax
import Kraken.Attribute
public import Kraken.BitVec
meta import Kraken.BitVec
public import Kraken.Effects
meta import Kraken.Effects
public import Kraken.Mem
meta import Kraken.Mem
public import Lean.ToExpr
meta import Lean.Elab.Deriving.Meta.ToExpr

@[expose] public section

namespace Kraken.AArch64

-- injective coercions only
attribute [-instance] BitVec.instNatCast
attribute [-instance] BitVec.instIntCast
instance : Coe Bool Nat where coe := Bool.toNat

attribute [kstep]
  BitVec.unsigned
  BitVec.ofInt_add
  BitVec.ofInt_toInt
  BitVec.signed
  BitVec.truncate

namespace RegOrSp
@[kstep] def base {w} (r : RegOrSp w) : XRegOrSp := match r with
  | .low r _ => r
end RegOrSp

namespace RegOrZr
@[kstep] def base {w} (r : RegOrZr w) : XRegOrXzr := match r with
  | .low r _ => r
end RegOrZr

structure Reg64s where
  X0 : UInt64 := 0
  X1 : UInt64 := 0
  X2 : UInt64 := 0
  X3 : UInt64 := 0
  X4 : UInt64 := 0
  X5 : UInt64 := 0
  X6 : UInt64 := 0
  X7 : UInt64 := 0
  X8 : UInt64 := 0
  X9 : UInt64 := 0
  X10 : UInt64 := 0
  X11 : UInt64 := 0
  X12 : UInt64 := 0
  X13 : UInt64 := 0
  X14 : UInt64 := 0
  X15 : UInt64 := 0
  X16 : UInt64 := 0
  X17 : UInt64 := 0
  X18 : UInt64 := 0
  X19 : UInt64 := 0
  X20 : UInt64 := 0
  X21 : UInt64 := 0
  X22 : UInt64 := 0
  X23 : UInt64 := 0
  X24 : UInt64 := 0
  X25 : UInt64 := 0
  X26 : UInt64 := 0
  X27 : UInt64 := 0
  X28 : UInt64 := 0
  X29 : UInt64 := 0
  X30 : UInt64 := 0
  SP : UInt64 := 0
  deriving Repr, BEq, DecidableEq, Hashable, Lean.ToExpr

@[kstep] def Reg64s.getXReg (s : Reg64s) (r : XReg) := match r with
  |  .X0 =>  s.X0 |  .X1 =>  s.X1 |  .X2 =>  s.X2 |  .X3 =>  s.X3
  |  .X4 =>  s.X4 |  .X5 =>  s.X5 |  .X6 =>  s.X6 |  .X7 =>  s.X7
  |  .X8 =>  s.X8 |  .X9 =>  s.X9 | .X10 => s.X10 | .X11 => s.X11
  | .X12 => s.X12 | .X13 => s.X13 | .X14 => s.X14 | .X15 => s.X15
  | .X16 => s.X16 | .X17 => s.X17 | .X18 => s.X18 | .X19 => s.X19
  | .X20 => s.X20 | .X21 => s.X21 | .X22 => s.X22 | .X23 => s.X23
  | .X24 => s.X24 | .X25 => s.X25 | .X26 => s.X26 | .X27 => s.X27
  | .X28 => s.X28 | .X29 => s.X29 | .X30 => s.X30

@[kstep] def Reg64s.getRegOrSp64 (s : Reg64s) (r : XRegOrSp) : RegWidth.W64.type := UInt64.toBitVec (match r with
  | .reg r => s.getXReg r
  | .SP => s.SP )

@[kstep] def Reg64s.getRegOrZr64 (s : Reg64s) (r : XRegOrXzr) : RegWidth.W64.type := UInt64.toBitVec (match r with
  | .reg r => s.getXReg r
  | .XZR => 0 ) -- Reads from XZR return constant 0.

@[kstep] def Reg64s.setXReg (regs : Reg64s) (r : XReg) (v : RegWidth.W64.type) : Reg64s :=
  let v := UInt64.ofBitVec v
  match r with
  |  .X0 => { regs with  X0 := v } |  .X1 => { regs with  X1 := v }
  |  .X2 => { regs with  X2 := v } |  .X3 => { regs with  X3 := v }
  |  .X4 => { regs with  X4 := v } |  .X5 => { regs with  X5 := v }
  |  .X6 => { regs with  X6 := v } |  .X7 => { regs with  X7 := v }
  |  .X8 => { regs with  X8 := v } |  .X9 => { regs with  X9 := v }
  | .X10 => { regs with X10 := v } | .X11 => { regs with X11 := v }
  | .X12 => { regs with X12 := v } | .X13 => { regs with X13 := v }
  | .X14 => { regs with X14 := v } | .X15 => { regs with X15 := v }
  | .X16 => { regs with X16 := v } | .X17 => { regs with X17 := v }
  | .X18 => { regs with X18 := v } | .X19 => { regs with X19 := v }
  | .X20 => { regs with X20 := v } | .X21 => { regs with X21 := v }
  | .X22 => { regs with X22 := v } | .X23 => { regs with X23 := v }
  | .X24 => { regs with X24 := v } | .X25 => { regs with X25 := v }
  | .X26 => { regs with X26 := v } | .X27 => { regs with X27 := v }
  | .X28 => { regs with X28 := v } | .X29 => { regs with X29 := v }
  | .X30 => { regs with X30 := v }

@[kstep] def Reg64s.setRegOrSp64 (regs : Reg64s) (r : XRegOrSp) (v : RegWidth.W64.type) : Reg64s :=
  match r with
  | .reg r => regs.setXReg r v
  | .SP => { regs with SP := UInt64.ofBitVec v }

@[kstep] def Reg64s.setRegOrZr64 (regs : Reg64s) (r : XRegOrXzr) (v : RegWidth.W64.type) : Reg64s :=
  match r with
  | .reg r => regs.setXReg r v
  | .XZR => regs -- Writes to XZR are dropped.

@[kstep] def Reg64s.getRegOrSp (s : Reg64s) {w} (r : RegOrSp w) : w.type :=
  (s.getRegOrSp64 r.base).take w.bits

@[kstep] def Reg64s.getRegOrZr (s : Reg64s) {w} (r : RegOrZr w) : w.type :=
  (s.getRegOrZr64 r.base).take w.bits

@[kstep] def Reg64s.setRegOrSp (s : Reg64s) {w} (r : RegOrSp w) (v : w.type) : Reg64s := match r with
  | .low r .W64 => s.setRegOrSp64 r v
  | .low r .W32 => s.setRegOrSp64 r (v.zeroExtend _)

@[kstep] def Reg64s.setRegOrZr (s : Reg64s) {w} (r : RegOrZr w) (v : w.type) : Reg64s := match r with
  | .low r .W64 => s.setRegOrZr64 r v
  | .low r .W32 => s.setRegOrZr64 r (v.zeroExtend _)

structure StatusFlags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving Repr, BEq, DecidableEq, Hashable, Lean.ToExpr

/-- How much of pointer authentication is implemented, as `ID_AA64ISAR1_EL1.APA`/`API` (or
`ID_AA64ISAR2_EL1.APA3`) reports it. Each level includes the ones before it. The value `0b0010`
(FEAT_EPAC) is modelled as `PAuth`, as in the 2026-03 pseudocode, which does not distinguish them.
QEMU does: with EPAC, signing a pointer whose extension bits differ inserts a zero PAC. -/
inductive PAuthLevel
  /-- FEAT_PAuth: the PAC replaces the PAC field; a failed authentication writes an error code. -/
  | PAuth
  /-- FEAT_PAuth2: the PAC is XORed into the PAC field, and XORed out again by authentication. -/
  | PAuth2
  /-- FEAT_FPAC: a failed `aut*` raises a PAC Fail exception. -/
  | FPAC
  /-- FEAT_FPACCOMBINE: so does a failed combined instruction (`retaa`, `retab`). -/
  | FPACCombine
  deriving Repr, BEq, DecidableEq

def PAuthLevel.pauth2 : PAuthLevel → Bool | .PAuth => false | _ => true
def PAuthLevel.fpac : PAuthLevel → Bool | .FPAC | .FPACCombine => true | _ => false
def PAuthLevel.fpacCombine : PAuthLevel → Bool | .FPACCombine => true | _ => false

/-- The translation parameters of one virtual address range that pointer authentication of
instruction addresses depends on: the lower range (`TTBR0`) holds the addresses with bit 55 clear,
the upper range (`TTBR1`) those with bit 55 set. -/
structure PAuthRange where
  /-- `EffectiveTBI` for instruction addresses: `TCR_EL1.TBIx = 1` and `TCR_EL1.TBIDx = 0`. -/
  tbi : Bool
  /-- `CalculateBottomPACBit`: `64 - TxSZ` for the effective `TCR_EL1.TxSZ`
  (`AArch64_PACEffectiveTxSZ`), the size of the range's virtual addresses. This is not checked: it
  must be a value that the architecture allows, which without FEAT_PAuth2 is at most 52 (the
  pseudocode asserts this). -/
  bottomPACBit : Nat
  deriving Repr, BEq, DecidableEq

/-- `ComputePAC(data, modifier, K<127:64>, K<63:0>)`, the PAC algorithm (QARMA5, QARMA3 or
IMPLEMENTATION DEFINED). There is no global instance: the semantics take the algorithm as an
instance argument, so a proof about pointer authentication holds for every algorithm. -/
class PACFunction where
  computePAC : (data modifier : BitVec 64) → (key : BitVec 128) → BitVec 64
export PACFunction (computePAC)

-- Opaque for the same reason as `Kraken.unresolvedLabel`.
opaque unimplementedPAC (_data _modifier : BitVec 64) (_key : BitVec 128) : BitVec 64 :=
  panic! "no PAC algorithm (PACFunction.unimplemented)"

/-- The PAC algorithm for running programs on a processor without FEAT_PAuth
(`MachineData.pauth = none`), where it is never called. If it is called, it panics and, as compiled
code continues after a panic, returns 0. -/
@[reducible] def PACFunction.unimplemented : PACFunction := ⟨unimplementedPAC⟩

/--
Pointer authentication of instruction addresses (FEAT_PAuth), as seen from EL0 in the EL1&0
translation regime (or EL2&0, reading `SCTLR_EL2` and `TCR_EL2` for `SCTLR_EL1` and `TCR_EL1`).
`MachineData.pauth = none` models a processor without FEAT_PAuth, on which the hint-space
instructions (`paciasp`, `autiasp`, ...) execute as `nop`.

`PAuth.addPAC` and `PAuth.authenticate` follow `AddPAC` and `Auth` of the Arm ARM pseudocode
(2026-03) for instruction keys, with `computePAC` from the `PACFunction` instance. Not modelled:
FEAT_PAuth_LR (Kraken has no `pacm`, so `PSTATE.PACM` is always clear), traps of PAuth
instructions to EL2 or EL3 (`HCR_EL2.API` and `SCR_EL3.API` are assumed set), and the PSTATE.BTYPE
and Guarded Control Stack checks.

`retaa` and `retab` branch to `PAuth.branchAddr` of the authenticated address
(`AArch64_BranchAddr`), which removes a top-byte tag. `br`, `blr` and `ret` branch to the register
value itself: Kraken has no top-byte-ignore configuration outside `PAuth`.
-/
structure PAuth where
  level : PAuthLevel
  /-- FEAT_CONSTPACFIELD: with FEAT_PAuth2, bit 55 always selects the address range. -/
  constPACField : Bool
  /-- `APIAKey_EL1` (`APIAKeyHi_EL1:APIAKeyLo_EL1`). -/
  keyA : BitVec 128
  /-- `APIBKey_EL1` (`APIBKeyHi_EL1:APIBKeyLo_EL1`). -/
  keyB : BitVec 128
  /-- `SCTLR_EL1.EnIA`: when clear, key A signs and authenticates nothing. -/
  enableA : Bool
  /-- `SCTLR_EL1.EnIB`. -/
  enableB : Bool
  /-- The lower address range (bit 55 clear). -/
  lower : PAuthRange
  /-- The upper address range (bit 55 set). -/
  upper : PAuthRange
  deriving Repr, BEq, DecidableEq

namespace PAuth

/-- Bits `hi` down to `lo`. -/
def bitRange (hi lo : Nat) : BitVec 64 := (BitVec.allOnes 64 >>> (63 - hi)) &&& (BitVec.allOnes 64 <<< lo)

/-- `Replicate(b)`. -/
def copies (b : Bool) : BitVec 64 := if b then BitVec.allOnes 64 else 0

/-- The bits of `a` where `m` is set and of `b` elsewhere. -/
def select (m a b : BitVec 64) : BitVec 64 := (a &&& m) ||| (b &&& ~~~m)

/-- `ptr` with its extension bits (`top_bit` down to `bottom_PAC_bit`, where `top_bit` is 55 with
TBI and 63 without) replaced by copies of `b`: `ext_ptr` of `AddPAC`, `original_ptr` of `Auth`. -/
def extend (tbi : Bool) (bottom : Nat) (b : Bool) (ptr : BitVec 64) : BitVec 64 :=
  select (bitRange (if tbi then 55 else 63) bottom) (copies b) ptr

/-- The PAC field: bits 54 down to `bottom_PAC_bit`, and bits 63 to 56 without TBI. -/
def field (tbi : Bool) (bottom : Nat) : BitVec 64 := (if tbi then 0 else bitRange 63 56) ||| bitRange 54 bottom

/-- The parameters of the address range that bit 55 of a pointer selects. -/
def range (pa : PAuth) (bit55 : Bool) : PAuthRange := if bit55 then pa.upper else pa.lower

/-- `selbit` of `AddPAC`: the bit that selects the address range of the pointer to sign. -/
def selbit (pa : PAuth) (ptr : BitVec 64) : Bool :=
  if (pa.level.pauth2 && pa.constPACField) || pa.lower.tbi || pa.upper.tbi then ptr.getLsbD 55
  else ptr.getLsbD 63

/-- `AddPAC(ptr, modifier, K, FALSE)`. -/
def addPAC [PACFunction] (pa : PAuth) (ptr modifier : BitVec 64) (k : BitVec 128) : BitVec 64 :=
  let tbi := (pa.range (ptr.getLsbD 55)).tbi
  let sel := pa.selbit ptr
  let bottom := (pa.range sel).bottomPACBit
  let pac := computePAC (extend tbi bottom sel ptr) modifier k
  if pa.level.pauth2 then
    select (bitRange 55 55) (copies sel) (ptr ^^^ (pac &&& field tbi bottom))
  else
    -- The PAC is corrupted if the pointer's extension bits are neither all zeros nor all ones.
    let topBit := if tbi then 55 else 63
    let ext := ptr &&& bitRange topBit bottom
    let pac := if ext == 0 || ext == bitRange topBit bottom then pac
      else pac ^^^ bitRange (topBit - 1) (topBit - 1)
    select (bitRange 55 55) (copies sel) (select (field tbi bottom) pac ptr)

/-- `Auth(ptr, modifier, K, FALSE, keyNumber, combined)`, or `none` for a PAC Fail exception. -/
def authenticate [PACFunction] (pa : PAuth) (ptr modifier : BitVec 64) (k : BitVec 128) (keyNumber combined : Bool) :
    Option (BitVec 64) :=
  let tbi := (pa.range (ptr.getLsbD 55)).tbi
  let bottom := (pa.range (ptr.getLsbD 55)).bottomPACBit
  let original := extend tbi bottom (ptr.getLsbD 55) ptr
  let pac := computePAC original modifier k
  if pa.level.pauth2 then
    let result := ptr ^^^ (pac &&& field tbi bottom)
    if (pa.level.fpacCombine || (pa.level.fpac && !combined)) && (!tbi || decide (bottom < 55))
        && extend tbi bottom (result.getLsbD 55) result != result then none
    else some result
  else if pac &&& field tbi bottom == ptr &&& field tbi bottom then some original
  else
    -- The error code `keyNumber:NOT(keyNumber)` goes in bits 54:53 with TBI, 62:61 without.
    let lo := if tbi then 53 else 61
    some (select (bitRange (lo + 1) lo) (copies (!keyNumber) ^^^ bitRange (lo + 1) (lo + 1)) original)

def key (pa : PAuth) : PACKey → BitVec 128
  | .A => pa.keyA
  | .B => pa.keyB

def enabled (pa : PAuth) : PACKey → Bool
  | .A => pa.enableA
  | .B => pa.enableB

/-- `AddPACIA(ptr, modifier)` or `AddPACIB(ptr, modifier)`. -/
def sign [PACFunction] (pa : PAuth) (key : PACKey) (ptr modifier : BitVec 64) : BitVec 64 :=
  if pa.enabled key then pa.addPAC ptr modifier (pa.key key) else ptr

/-- `AuthIA(ptr, modifier, combined)` or `AuthIB(ptr, modifier, combined)`, or `none` for a PAC Fail
exception. `combined` is set for `retaa` and `retab`. -/
def auth [PACFunction] (pa : PAuth) (key : PACKey) (combined : Bool) (ptr modifier : BitVec 64) : Option (BitVec 64) :=
  if pa.enabled key then
    pa.authenticate ptr modifier (pa.key key) (match key with | .A => false | .B => true) combined
  else some ptr

/-- `ptr` is an address of the range that its bit 55 selects, whose addresses have at most 56 bits:
its extension bits are copies of bit 55. -/
def Canonical (pa : PAuth) (ptr : BitVec 64) : Prop :=
  let r := pa.range (ptr.getLsbD 55)
  r.bottomPACBit ≤ 56 ∧ extend r.tbi r.bottomPACBit (ptr.getLsbD 55) ptr = ptr

private theorem getLsbD_bitRange (hi lo i : Nat) :
    (bitRange hi lo).getLsbD i = (decide (lo ≤ i) && decide (i ≤ hi) && decide (i < 64)) := by
  simp only [bitRange, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_shiftLeft]
  rw [Bool.eq_iff_iff]; simp; omega

private theorem getLsbD_select (m a b : BitVec 64) (i : Nat) :
    (select m a b).getLsbD i = if m.getLsbD i then a.getLsbD i else b.getLsbD i := by
  simp only [select, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases h : i < 64
  · cases m.getLsbD i <;> simp [h]
  · simp [BitVec.getLsbD_of_ge _ i (by omega : 64 ≤ i)]

private theorem getLsbD_copies (b : Bool) (i : Nat) : (copies b).getLsbD i = (b && decide (i < 64)) := by
  cases b
  · simp [copies]
  · simp only [copies, ↓reduceIte, BitVec.getLsbD_allOnes, Bool.true_and]

private theorem getLsbD_extend (tbi : Bool) (bottom : Nat) (b : Bool) (ptr : BitVec 64) (i : Nat) :
    (extend tbi bottom b ptr).getLsbD i =
      if bottom ≤ i ∧ i ≤ (if tbi then 55 else 63) then b && decide (i < 64) else ptr.getLsbD i := by
  rw [extend, getLsbD_select, getLsbD_bitRange, getLsbD_copies]
  by_cases h : i < 64 <;> simp [h] <;> split <;> simp_all <;> omega

private theorem getLsbD_field (tbi : Bool) (bottom i : Nat) :
    (field tbi bottom).getLsbD i =
      ((!tbi && decide (56 ≤ i) && decide (i ≤ 63)) || (decide (bottom ≤ i) && decide (i ≤ 54))) := by
  rw [Bool.eq_iff_iff]; cases tbi <;> simp [field, getLsbD_bitRange] <;> omega

private theorem selbit_of_canonical {pa : PAuth} {ptr : BitVec 64} (h : pa.Canonical ptr) :
    pa.selbit ptr = ptr.getLsbD 55 := by
  obtain ⟨hb, hext⟩ := h
  unfold selbit
  split
  · rfl
  · rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    have h63 := congrArg (·.getLsbD 63) hext
    have htbi : (pa.range (ptr.getLsbD 55)).tbi = false := by cases ptr.getLsbD 55 <;> simp [range, hc]
    simp only [getLsbD_extend, htbi, Bool.false_eq_true, ↓reduceIte,
      show _ ≤ 63 ∧ 63 ≤ 63 from ⟨Nat.le_trans hb (by decide), Nat.le_refl _⟩] at h63
    simpa using h63.symm

/-- Signing a canonical address inserts its PAC: the extension bits need no restoring and the PAC
is not corrupted. -/
private theorem addPAC_of_canonical [PACFunction] {pa : PAuth} {ptr : BitVec 64} (modifier : BitVec 64) (k : BitVec 128)
    (h : pa.Canonical ptr) :
    pa.addPAC ptr modifier k =
      let r := pa.range (ptr.getLsbD 55)
      let pac := computePAC ptr modifier k
      select (bitRange 55 55) (copies (ptr.getLsbD 55))
        (if pa.level.pauth2 then ptr ^^^ (pac &&& field r.tbi r.bottomPACBit)
        else select (field r.tbi r.bottomPACBit) pac ptr) := by
  have hsel := selbit_of_canonical h
  obtain ⟨hb, hext⟩ := h
  simp only [addPAC, hsel, hext]
  split
  · rfl
  · generalize ptr.getLsbD 55 = p at *
    generalize (pa.range p).tbi = tbi at *
    generalize (pa.range p).bottomPACBit = bottom at *
    suffices ptr &&& bitRange (if tbi then 55 else 63) bottom
        = copies p &&& bitRange (if tbi then 55 else 63) bottom by
      rw [this]
      cases p
      · simp [copies]
      · simp only [copies, ↓reduceIte, BitVec.allOnes_and, beq_self_eq_true, Bool.or_true]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := congrArg (·.getLsbD i) hext
    cases tbi <;> simp only [getLsbD_extend, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and,
      getLsbD_bitRange, getLsbD_copies] at this ⊢ <;> grind

/-- Authenticating a signed address with the same key and modifier gives it back. -/
theorem auth_sign [PACFunction] (pa : PAuth) (key : PACKey) (combined : Bool) {ptr modifier : BitVec 64}
    (h : pa.Canonical ptr) : pa.auth key combined (pa.sign key ptr modifier) modifier = some ptr := by
  simp only [sign, auth]
  split
  · rw [addPAC_of_canonical _ _ h]
    obtain ⟨hb, hext⟩ := h
    generalize hp : ptr.getLsbD 55 = p at hb hext
    generalize hc : computePAC ptr modifier (pa.key key) = c
    have h55 : ∀ x : BitVec 64, (select (bitRange 55 55) (copies p) x).getLsbD 55 = p := by
      intro x; simp only [getLsbD_select, getLsbD_bitRange, getLsbD_copies]; simp
    cases hl : pa.level.pauth2 <;> simp only [authenticate, hl, h55, ↓reduceIte, Bool.false_eq_true]
    all_goals
      generalize (pa.range p).tbi = tbi at *
      generalize (pa.range p).bottomPACBit = bottom at *
      have hx := fun i => congrArg (·.getLsbD i) hext
      simp only [getLsbD_extend] at hx
    · -- FEAT_PAuth: the PAC field holds the PAC of the restored address.
      rw [show extend tbi bottom p (select (bitRange 55 55) (copies p) (select (field tbi bottom) c ptr)) = ptr by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := hx i
        cases tbi <;> simp only [Bool.false_eq_true, ↓reduceIte, getLsbD_extend, getLsbD_field,
          getLsbD_select, getLsbD_bitRange, getLsbD_copies] at this ⊢ <;> grind, hc]
      simp only [show c &&& field tbi bottom =
          select (bitRange 55 55) (copies p) (select (field tbi bottom) c ptr) &&& field tbi bottom by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        cases tbi <;> simp only [getLsbD_field, getLsbD_select, getLsbD_bitRange, BitVec.getLsbD_and,
          getLsbD_copies] <;> grind, beq_self_eq_true, ↓reduceIte]
    · -- FEAT_PAuth2: XORing the PAC out again restores the address, which passes the FPAC check.
      rw [show extend tbi bottom p (select (bitRange 55 55) (copies p) (ptr ^^^ (c &&& field tbi bottom))) = ptr by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have := hx i
        cases tbi <;> simp only [Bool.false_eq_true, ↓reduceIte, getLsbD_extend, getLsbD_field,
          getLsbD_select, getLsbD_bitRange, BitVec.getLsbD_xor, BitVec.getLsbD_and, getLsbD_copies] at this ⊢
        all_goals
          by_cases hi55 : i = 55
          · subst hi55 hp; simp
          · split
            · simp_all
            · cases ptr.getLsbD i <;> cases c.getLsbD i <;> simp <;> grind, hc]
      rw [show select (bitRange 55 55) (copies p) (ptr ^^^ (c &&& field tbi bottom)) ^^^
          (c &&& field tbi bottom) = ptr by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        cases tbi <;> simp only [getLsbD_field, getLsbD_select, getLsbD_bitRange, BitVec.getLsbD_xor,
          BitVec.getLsbD_and, getLsbD_copies] <;> grind]
      simp only [hp, hext, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · rfl

/-- `AArch64_BranchAddr(vaddress, EL0)`: where top-byte-ignore applies to instruction addresses
(in the range that bit 55 selects), the top byte becomes copies of bit 55. -/
def branchAddr (pa : PAuth) (vaddress : BitVec 64) : BitVec 64 :=
  if (pa.range (vaddress.getLsbD 55)).tbi then select (bitRange 63 56) (copies (vaddress.getLsbD 55)) vaddress
  else vaddress

end PAuth

/-- The access of a load-exclusive, as the local Exclusives monitor records it: its address, its size in
bytes, whether it is of a pair of registers, and whether its encoding makes it TagChecked
(`BaseAddrExpr.tagChecked`). -/
structure Reservation where
  addr : BitVec 64
  bytes : Nat
  pair : Bool
  tagChecked : Bool
  deriving Repr, BEq, DecidableEq

/-- The state of the local Exclusives monitor (Arm ARM B2.12.1). -/
inductive Monitor where
  /-- The Open Access state. -/
  | openAccess
  /-- The Exclusive Access state, marked by the load-exclusive `r`. -/
  | exclusiveAccess (r : Reservation)
  /-- UNKNOWN, as Arm leaves it after a store-exclusive to an address other than that of the
  load-exclusive `r` (B2.12.5): Open, or still Exclusive Access marked by `r`. -/
  | unknown (r : Reservation)
  deriving Repr, BEq, DecidableEq

structure MachineData where -- does not include code or program position
  regs : Reg64s := {}
  status : StatusFlags := .mk false false false false
  tpidrEL0 : UInt64 := 0
  pauth : Option PAuth := none
  /-- The local Exclusives monitor (Arm ARM B2.12). A load-exclusive sets it to its access, `clrex`
  opens it, and a store-exclusive that does not fault opens it, or leaves it UNKNOWN
  (`BaseAddrExpr.interpStoreExclusive`). Other instructions leave it unchanged.

  This is a sequential abstraction of the local monitor: it records virtual, not physical, addresses,
  and there is no global monitor. Arm also lets the monitor be cleared at any time (B2.12.5), and
  stores other than store-exclusives clear it or not (IMPLEMENTATION DEFINED, B2.12.1). Kraken never
  clears it there. A store-exclusive after such a clearing fails, which every aligned case below
  allows, `exclusive_pass`'s `false` for an exact match among them. -/
  excl : Monitor := .openAccess
  dmem : DataMem := ∅
  /-- The bytes of memory whose values are UNKNOWN (B2.12.5, after a mismatched store-exclusive), which
  are not in `dmem`. Each holds one of its values, which a final state shows, but an UNKNOWN value may
  differ from one read to the next, so each load of the byte takes a fresh one (`MachineData.load`). A
  store makes it known again (`MachineData.write`). -/
  unknownMem : DataMem := ∅
  deriving Repr, BEq, DecidableEq

open Kraken (NondetSupportingType require_access)

instance : NondetSupportingType StatusFlags where
  from_hash h := let h := h.toBitVec; (.mk h[0] h[1] h[2] h[3])

/-- Whether a failing store-exclusive checks its access first (`check`) or fails without one (`skip`),
as Arm permits (`MachineData.storeExclusiveAt`). -/
inductive Access | check | skip
  deriving Repr, BEq, DecidableEq

instance : NondetSupportingType Access where
  from_hash h := if h % 2 != 0 then .skip else .check
  enumerated := true

theorem Access.forall {p : Access → Prop} : (∀ a, p a) ↔ p .check ∧ p .skip :=
  ⟨fun h => ⟨h _, h _⟩, fun ⟨hc, hs⟩ a => by cases a <;> assumption⟩

abbrev MachineState := Kraken.MachineState MachineData

abbrev Effects := Kraken.Effects MachineData
export Kraken.Effects (unimplemented nonmem_load nonmem_store undefined require_read_access require_write_access require_exec_access)

-- the unused `Std.Rco Int64` argument and the unmodified `MachineData` return
-- value are present for uniformity with RegOrMem.interp
def RegOrSp.interp {w} (r : RegOrSp w) (s : MachineData) (_ : Std.Rco Int64)
  (ret : w.type → MachineData → Effects) : Effects :=
  ret (s.regs.getRegOrSp r) s

def RegOrZr.interp {w} (r : RegOrZr w) (s : MachineData) (_ : Std.Rco Int64)
  (ret : w.type → MachineData → Effects) : Effects :=
  ret (s.regs.getRegOrZr r) s

/-- Whether each of the `n` bytes from `addr` is in memory, known (`dmem`) or UNKNOWN (`unknownMem`). -/
def MachineData.mapped (s : MachineData) (addr : BitVec 64) (n : Nat) : Bool :=
  (List.range n).all fun i => let a := addr + .ofNat 64 i; s.dmem.contains a || s.unknownMem.contains a

/-- The `n` bytes from `addr`, each of them in memory (`mapped`): a fresh UNKNOWN value, an `undefined`
choice, for each UNKNOWN one. -/
@[kstep] def MachineData.readBytes (s : MachineData) (addr : BitVec 64) : Nat → (List UInt8 → Effects) → Effects
  | 0, k => k []
  | n + 1, k =>
    let rest (b : UInt8) := s.readBytes (addr + 1) n fun bs => k (b :: bs)
    match s.dmem.get? addr with
    | .some b => rest b
    | .none => .undefined fun b : BitVec 8 => rest ⟨b⟩

/-- `s` with the bytes `bs` stored from `addr`, each of them known. -/
def MachineData.write (s : MachineData) (addr : BitVec 64) (bs : List UInt8) : MachineData :=
  { s with dmem := Mem.storeBytes s.dmem addr bs,
           unknownMem := (List.range bs.length).foldl (fun m i => m.erase (addr + .ofNat 64 i)) s.unknownMem }

/-- An UNKNOWN value of each byte of memory, by address. As for `BitVec 8`, hash 0 and hash -1 make every
byte all zeros and all ones. -/
instance : NondetSupportingType (BitVec 64 → BitVec 8) where
  from_hash h _ := h.toBitVec.setWidth 8

/-- The memory `k`, a device callback (`nonmem_load`, `nonmem_store`), sees: `dmem`, with each UNKNOWN
byte present at a fresh UNKNOWN value, an `undefined` choice on each callback, as each load of the byte
takes one (`readBytes`). -/
@[kstep] def MachineData.deviceView (s : MachineData) (k : DataMem → Effects) : Effects :=
  if s.unknownMem.isEmpty then k s.dmem
  else .undefined fun v : BitVec 64 → BitVec 8 => k (s.dmem.union (s.unknownMem.map fun a _ => ⟨v a⟩))

/-- `s` after a device callback that saw `view` (`deviceView`) and returned `dmem`. An UNKNOWN byte that
the callback changed or removed is no longer UNKNOWN. One it returned with the value it saw stays UNKNOWN,
even if the device wrote that value: the interface does not say which bytes a callback wrote, and staying
UNKNOWN, a set of values that includes this one, is a sound over-approximation. With UNKNOWN bytes, it
takes time in the capacity of `unknownMem`, which erasing bytes does not shrink: `ExtHashMap` exposes no
iteration to rebuild it from its entries, so compacting it would need an iterable representation. -/
def MachineData.afterDevice (s : MachineData) (view dmem : DataMem) : MachineData :=
  if s.unknownMem.isEmpty then { s with dmem } else
  let unknownMem := s.unknownMem.filter fun a _ => dmem.get? a == view.get? a
  { s with dmem := dmem.diff unknownMem, unknownMem }

-- Since MMIO can cause devices to do arbitrary actions, a load might actually
-- *modify* memory. For instance:
-- A TEST instruction might load a flag from an MMIO address and bitwise-and it with
-- an immediate, and if the result is non-zero, it might mean that some device has
-- finished processing a buffer and therefore now passes ownership of that buffer
-- to the CPU.
-- Note that `ret` takes a whole `MachineData` instead of only `DataMem`, which
-- provides a bit more flexibility than we need: MachineData.load might change
-- dmem, but will not change the registers or status flags.
-- But this superfluous flexibility helps us simplify the state-threading:
-- Instead of writing `fun v dmem => ... { s with dmem } ...` everywhere, we
-- can just write `fun v s => ...` and the new `s` will shadow the old `s`.
def MachineData.load
  (s : MachineData) (addr : BitVec 64) (w : MemWidth)
  (ret : w.type → MachineData → Effects): Effects :=
  require_access require_read_access addr (UInt64.ofNat w.bytes) (fun _unit =>
    match Mem.loadInt s.dmem addr w.bytes with
    | .some i => ret (.ofInt _ i) s
    | .none =>
      if s.mapped addr w.bytes then s.readBytes addr w.bytes fun bs => ret (.ofInt _ (Int.ofBytes bs)) s
      else s.deviceView fun view => nonmem_load view addr w.bits (fun v dmem => ret v (s.afterDevice view dmem)))

def MachineData.store (s : MachineData) (addr : BitVec 64) {w : MemWidth} (v : w.type) (ret: MachineData → Effects) : Effects :=
  require_access require_write_access addr (UInt64.ofNat w.bytes) (fun _unit =>
    match Mem.loadInt s.dmem addr w.bytes with
    | .some _ =>
        ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }
    | .none =>
      if s.mapped addr w.bytes then ret (s.write addr (Int.toBytes w.bytes v.toInt))
      else s.deviceView fun view => nonmem_store view addr v (fun dmem => ret (s.afterDevice view dmem)))

/-- The values `m(S)` that the linker and loader supply for symbols (`SymModifier`). There is no
global instance: the semantics take the resolver as an instance argument, so a proof assumes what
it needs about it. The semantics use these values whole, so they describe a linked program only if
each of its relocations is in range, as AAELF64 requires. A successful link is not enough: GNU ld
2.46 truncates some out-of-range GOT and TLS displacements of `adrp`, `adr` and literal loads. -/
class SymbolResolver where
  symbol? : SymModifier → Label → Option Int64
export SymbolResolver (symbol?)

/-- The resolver that supplies no values, for running programs that use no relocation operators. -/
@[reducible] def SymbolResolver.empty : SymbolResolver := ⟨fun _ _ => none⟩

-- Opaque for the same reason as `Kraken.unresolvedLabel`.
opaque unresolvedSymbol (m : SymModifier) (l : Label) : Int64 :=
  panic! s!"unresolved symbol: {l} ({repr m})"

def SymbolResolver.symbol! [SymbolResolver] (m : SymModifier) (l : Label) : Int64 :=
  match symbol? m l with
  | .some a => a
  | .none => unresolvedSymbol m l

export SymbolResolver (symbol!)

@[simp]
theorem SymbolResolver.symbol!_of_symbol? {_ : SymbolResolver} {m : SymModifier} {l : Label} {a : Int64}
    (h : symbol? m l = some a) : symbol! m l = a := by
  simp [symbol!, h]

open Kraken (Labels label!)
@[kstep] def ConstExpr.interp! [Labels] [SymbolResolver] : ConstExpr → Std.Rco Int64 → Int64
  | .label l, _ => label! l
  | .int64 i, _ => i
  | .before_current_instruction, r => r.lower
  | .after_current_instruction, r => r.upper
  | .add e1 e2, p => e1.interp! p + e2.interp! p
  | .sub e1 e2, p => e1.interp! p - e2.interp! p
  | .pg_hi21 e, p =>
    let val := BitVec.ofInt 64 (Int64.toInt (e.interp! p))
    let page := val &&& ~~~0xFFF#64
    Int64.ofNat page.toNat
  | .lo12 e, p =>
    let val := BitVec.ofInt 64 (Int64.toInt (e.interp! p))
    let lo := val &&& 0xFFF#64
    Int64.ofNat lo.toNat
  | .got_entry e l, _ => symbol! (.gotEntry e) l
  | .got_entry_lo12 e l, _ =>
    let val := BitVec.ofInt 64 (Int64.toInt (symbol! (.gotEntry e) l))
    Int64.ofNat (val &&& 0xFFF#64).toNat
  | .tprel_hi12 l a, _ =>
    let val := BitVec.ofInt 64 (Int64.toInt (symbol! .tprel l + a))
    Int64.ofNat ((val >>> 12) &&& 0xFFF#64).toNat
  | .tprel_lo12_nc l a, _ =>
    let val := BitVec.ofInt 64 (Int64.toInt (symbol! .tprel l + a))
    Int64.ofNat (val &&& 0xFFF#64).toNat

@[kstep] def ConstExpr.evalBranchTarget [Labels] [SymbolResolver] (target : ConstExpr) (p : Std.Rco Int64) : Int64 :=
  match target with
  | .int64 imm => p.lower + imm
  | _ => target.interp! p

@[kstep] def _root_.BitVec.apply_extend (v : BitVec 64) (ext : Extend) :=
  let extended := match ext.type with
               | .UXTB => (v.take MemWidth.W8.bits).unsigned
               | .SXTB => (v.take MemWidth.W8.bits).signed
               | .UXTH => (v.take MemWidth.W16.bits).unsigned
               | .SXTH => (v.take MemWidth.W16.bits).signed
               | .UXTW => (v.take MemWidth.W32.bits).unsigned
               | .SXTW => (v.take MemWidth.W32.bits).signed
               | .UXTX => v.unsigned
               | .SXTX => v.signed
  let shifted := match ext.amount with
                 | .E0 => extended
                 | .E1 => extended <<< 1
                 | .E2 => extended <<< 2
                 | .E3 => extended <<< 3
                 | .E4 => extended <<< 4
  shifted

@[kstep] def _root_.BitVec.apply_mem_extend (v : BitVec 64) (ext : MemExtend) :=
  let extended := match ext.type with
               | .UXTW => (v.take MemWidth.W32.bits).unsigned
               | .SXTW => (v.take MemWidth.W32.bits).signed
               | .UXTX => v.unsigned
               | .SXTX => v.signed
  let shifted := match ext.amount with
                 | .E0 => extended
                 | .E1 => extended <<< 1
                 | .E2 => extended <<< 2
                 | .E3 => extended <<< 3
  shifted

@[kstep] def ExtRegExpr.interp (er : ExtRegExpr) (s : Reg64s) (_ : Std.Rco Int64) :=
  (s.getRegOrZr64 er.reg.reg.base).apply_extend er.ext

@[kstep] def MemExtRegExpr.interp (er : MemExtRegExpr) (s : Reg64s) (_ : Std.Rco Int64) :=
  (s.getRegOrZr64 er.reg.reg.base).apply_mem_extend er.ext

@[kstep] def ExtOrImmReg.interp [Labels] [SymbolResolver] {w : RegWidth} (expr : ExtOrImmReg) (s : Reg64s) (p : Std.Rco Int64) : w.type :=
  match expr with
  | .ext e =>
    BitVec.ofInt w.bits (e.interp s p)
  | .imm i =>
    let imm := Int64.toInt (i.imm.interp! p)
    match i.shift with
    | .S0 => BitVec.ofInt w.bits (imm)
    | .S12 => BitVec.ofInt w.bits (imm <<< 12)

@[kstep] def ShiftRegExpr.interp {w} (expr : ShiftRegExpr w) (s : Reg64s) (_ : Std.Rco Int64) : w.type :=
  let base := s.getRegOrZr expr.reg
  let amount := (Int64.toInt expr.amount).toNat
  match expr.shift with
  | .LSL => base <<< amount
  | .LSR => base.ushiftRight amount
  | .ASR => base.sshiftRight amount
  | .ROR => base.rotateRight amount

@[kstep] def AddrExpr.eval [Labels] [SymbolResolver] (mem : AddrExpr) (s : MachineData) (p : Std.Rco Int64) : BitVec 64 × MachineData :=
  let base := (s.regs.getRegOrSp mem.base).signed
  match mem.off with
  | .reg r =>
    let off := r.interp s.regs p
    (BitVec.ofInt 64 (base + off), s)
  | .imm i =>
    let off := Int64.toInt (i.imm.interp! p)
    let addr := match i.index with
      | some .Post => BitVec.ofInt 64 base
      | _ => BitVec.ofInt 64 (base + off)
    let s' := match i.index with
      | some _ => { s with regs := s.regs.setRegOrSp mem.base (BitVec.ofInt 64 (base + off)) }
      | none => s
    (addr, s')

/-- The check of `sp`'s alignment for an access with `sp` as its base (`CheckSPAlignment`, J1.2.3.113): an
SP alignment fault (`unaligned_sp`) unless `sp` is a multiple of 16. Arm makes the check at EL0 only with
`SCTLR_EL1.SA0` set. Kraken models the platform's configuration, arm64 Linux's, which sets it
(`SCTLR_EL1_SA0` in the kernel's `INIT_SCTLR_EL1_MMU_ON`). QEMU's user mode does not make the check, and
no test depends on that difference: none accesses memory through a misaligned `sp`, and the fuzzer keeps
no instruction that faults in Kraken. -/
@[kstep] def AddrExpr.checkSPAlignment (mem : AddrExpr) (s : MachineData) (ok : Unit → Effects) : Effects :=
  match mem.base with
  | .SP =>
    if s.regs.getRegOrSp .SP % 16#64 != 0#64 then
      .unaligned_sp (s.regs.getRegOrSp .SP)
    else
      ok ()
  | _ => ok ()

@[kstep] def AddrExpr.interpLoad [Labels] [SymbolResolver] {w : MemWidth} (mem : AddrExpr) (s : MachineData) (p : Std.Rco Int64) (ret : w.type → MachineData → Effects) :=
  mem.checkSPAlignment s (fun _unit =>
    let (addr, s') := mem.eval s p
    s'.load addr w ret)

@[kstep] def AddrExpr.interpStore [Labels] [SymbolResolver] {w : MemWidth} (mem : AddrExpr) (s : MachineData) (p : Std.Rco Int64)
    (val : w.type) (next : MachineData → Effects) : Effects :=
  mem.checkSPAlignment s (fun _unit =>
    let (addr, s') := mem.eval s p
    s'.store addr (w := w) val next)

@[kstep] def UnscaledAddrExpr.eval [Labels] [SymbolResolver] (mem : UnscaledAddrExpr) (s : MachineData) (p : Std.Rco Int64) : BitVec 64 :=
  let base := (s.regs.getRegOrSp mem.base).signed
  let off := Int64.toInt (mem.imm.interp! p)
  BitVec.ofInt 64 (base + off)

/-- The check of `sp`'s alignment, as `AddrExpr.checkSPAlignment`. -/
@[kstep] def UnscaledAddrExpr.checkSPAlignment (mem : UnscaledAddrExpr) (s : MachineData) (ok : Unit → Effects) : Effects :=
  match mem.base with
  | .SP =>
    if s.regs.getRegOrSp .SP % 16#64 != 0#64 then
      .unaligned_sp (s.regs.getRegOrSp .SP)
    else
      ok ()
  | _ => ok ()

@[kstep] def UnscaledAddrExpr.interpLoad [Labels] [SymbolResolver] {w : MemWidth} (mem : UnscaledAddrExpr) (s : MachineData) (p : Std.Rco Int64) (ret : w.type → MachineData → Effects) :=
  mem.checkSPAlignment s (fun _unit =>
    let addr := mem.eval s p
    s.load addr w ret)

@[kstep] def UnscaledAddrExpr.interpStore [Labels] [SymbolResolver] {w : MemWidth} (mem : UnscaledAddrExpr) (s : MachineData) (p : Std.Rco Int64)
    (val : w.type) (next : MachineData → Effects) : Effects :=
  mem.checkSPAlignment s (fun _unit =>
    let addr := mem.eval s p
    s.store addr (w := w) val next)

@[kstep] def BaseAddrExpr.eval (mem : BaseAddrExpr) (s : MachineData) : BitVec 64 :=
  s.regs.getRegOrSp mem.base

/-- The check of `sp`'s alignment, as `AddrExpr.checkSPAlignment`. -/
@[kstep] def BaseAddrExpr.checkSPAlignment (mem : BaseAddrExpr) (s : MachineData) (ok : Unit → Effects) : Effects :=
  match mem.base with
  | .SP =>
    if s.regs.getRegOrSp .SP % 16#64 != 0#64 then
      .unaligned_sp (s.regs.getRegOrSp .SP)
    else
      ok ()
  | _ => ok ()

/-- An access of `bytes` bytes at `addr` that must be naturally aligned raises an Alignment fault
(`alignment_fault`) when `addr` is not a multiple of `bytes`. Without FEAT_LSE2, load-acquire and
store-release accesses must be, whatever `SCTLR_ELx.A` is (Arm ARM B2.8.2). Kraken models a processor
without FEAT_LSE2. -/
@[kstep] def checkAlignment (addr : BitVec 64) (bytes : Nat) (ok : Unit → Effects) : Effects :=
  if addr % BitVec.ofNat 64 bytes != 0#64 then
    .alignment_fault addr bytes
  else
    ok ()

-- `eval` does not check `sp`'s alignment, so `checkSPAlignment` comes first, then the alignment of the
-- access itself.
@[kstep] def BaseAddrExpr.interpLoad {w : MemWidth} (mem : BaseAddrExpr) (s : MachineData) (ret : w.type → MachineData → Effects) :=
  mem.checkSPAlignment s (fun _unit =>
    let addr := mem.eval s
    checkAlignment addr w.bytes (fun _unit =>
      s.load addr w ret))

@[kstep] def BaseAddrExpr.interpStore {w : MemWidth} (mem : BaseAddrExpr) (s : MachineData)
    (val : w.type) (next : MachineData → Effects) : Effects :=
  mem.checkSPAlignment s (fun _unit =>
    let addr := mem.eval s
    checkAlignment addr w.bytes (fun _unit =>
      s.store addr (w := w) val next))

/-- The value an atomic memory operation `op` stores, from the value `old` it reads and its register
operand `v`. -/
@[kstep] def AtomicOp.apply {n} (op : AtomicOp) (old v : BitVec n) : BitVec n :=
  match op with
  | .ADD => old + v
  | .CLR => old &&& ~~~v
  | .EOR => old ^^^ v
  | .SET => old ||| v
  | .SWP => v

/-- An atomic access of `bytes` bytes at `[Xn|SP]` (Arm ARM `MemAtomic`), which `body` performs at the
address. After `sp`'s and the access's alignment checks, it requires read and write permission for all
its bytes, whether or not it then writes. The loads and stores of `body` then require their own
permission, as Kraken's loads and stores do. -/
@[kstep] def BaseAddrExpr.interpAtomic (mem : BaseAddrExpr) (s : MachineData) (bytes : Nat)
    (body : BitVec 64 → Effects) : Effects :=
  mem.checkSPAlignment s (fun _unit =>
    let addr := mem.eval s
    checkAlignment addr bytes (fun _unit =>
      require_access require_read_access addr (UInt64.ofNat bytes) (fun _unit =>
        require_access require_write_access addr (UInt64.ofNat bytes) (fun _unit =>
          body addr))))

/-- A compare and swap whose comparison fails may or may not write back the value it read (Arm ARM
`MemAtomic`, `Unpredictable_WRITEFAILEDCAS`), which leaves the same bytes either way. The choice is
unlabelled. Only the write requires write permission of its own. -/
@[kstep] def writeFailedCAS (s : MachineData) (write : (MachineData → Effects) → Effects)
    (ret : MachineData → Effects) : Effects :=
  .undefined fun written : Bool => if written then write ret else ret s

/-- `ld<op>` and `swp` on `w` at `[Xn|SP]`: reads `old`, stores `op.apply old v`, and returns `old`. -/
@[kstep] def BaseAddrExpr.interpAtomicOp {w : MemWidth} (mem : BaseAddrExpr) (s : MachineData) (op : AtomicOp)
    (v : w.type) (ret : w.type → MachineData → Effects) : Effects :=
  mem.interpAtomic s w.bytes (fun addr =>
    s.load addr w (fun old s' =>
      s'.store addr (w := w) (op.apply old v) (ret old)))

/-- Compare and swap on `w` at `[Xn|SP]`: reads `old`, stores `new` if `old = cmp`, and returns `old`. -/
@[kstep] def BaseAddrExpr.interpCAS {w : MemWidth} (mem : BaseAddrExpr) (s : MachineData) (cmp new : w.type)
    (ret : w.type → MachineData → Effects) : Effects :=
  mem.interpAtomic s w.bytes (fun addr =>
    s.load addr w (fun old s' =>
      if old == cmp then s'.store addr (w := w) new (ret old)
      else writeFailedCAS s' (s'.store addr (w := w) old) (ret old)))

/-- Compare and swap pair on two `w` registers at `[Xn|SP]`: a single access of twice their size, whose
lower half belongs to the first register of each pair. Reads `old`, stores `new2 ++ new1` if `old` is
`cmp2 ++ cmp1`, and returns the halves of `old`. -/
@[kstep] def BaseAddrExpr.interpCASP {w : RegWidth} (mem : BaseAddrExpr) (s : MachineData)
    (cmp1 cmp2 new1 new2 : w.type) (ret : w.type → w.type → MachineData → Effects) : Effects :=
  mem.interpAtomic s w.pair.bytes (fun addr =>
    s.load addr w.pair (fun old s' =>
      let old1 : w.type := old.extractLsb' 0 w.bits
      let old2 : w.type := old.extractLsb' w.bits w.bits
      if old1 == cmp1 && old2 == cmp2 then
        s'.store addr (w := w.pair) ((new2 ++ new1).setWidth w.pair.bits) (ret old1 old2)
      else writeFailedCAS s' (s'.store addr (w := w.pair) old) (ret old1 old2)))

@[kstep] def Literal.interpLoad [Labels] [SymbolResolver] {w : MemWidth} (expr : Literal) (s : MachineData) (p : Std.Rco Int64) (ret : w.type → MachineData → Effects) : Effects :=
  match expr with
  | .addr addr_expr => -- Load from address.
    let addr_val := label! addr_expr.label
    let addr := BitVec.ofInt 64 (Int64.toInt addr_val)
    s.load addr w ret
  | .got_entry e l =>
    s.load (BitVec.ofInt 64 (Int64.toInt (symbol! (.gotEntry e) l))) w ret
  | .pool litpool_expr => -- Bypass loading and return value directly.
    let val := litpool_expr.expr.interp! p
    let val_bv : w.type := BitVec.ofInt w.bits (Int64.toInt val)
    ret val_bv s

@[kstep] def AddrOrLit.interpLoad [Labels] [SymbolResolver] {w : MemWidth} (expr : AddrOrLit) (s : MachineData) (p : Std.Rco Int64) (ret : w.type → MachineData → Effects) :=
  match expr with
  | .addr addr_expr => addr_expr.interpLoad s p ret
  | .lit lit_expr => lit_expr.interpLoad s p ret

@[kstep] def MachineData.setRegOrSp (s : MachineData) {w} (r : RegOrSp w) (v : w.type) (ret : MachineData → Effects) : Effects :=
  ret { s with regs := s.regs.setRegOrSp r v }

@[kstep] def MachineData.setRegOrZr (s : MachineData) {w} (r : RegOrZr w) (v : w.type) (ret : MachineData → Effects) : Effects :=
  ret { s with regs := s.regs.setRegOrZr r v }

/-- `s` with the monitor marked by the load-exclusive `r`. -/
@[kstep] def MachineData.reserve (s : MachineData) (r : Reservation) : MachineData :=
  { s with excl := .exclusiveAccess r }

/-- Whether the encoding of an exclusive with the base `mem` makes its access TagChecked, its base being
other than `sp` (C6.2 decode, `let tagchecked : boolean = n != 31`). Whether the access then is
TagChecked depends on the configuration (J1.2.3.95 `AArch64_AccessIsTagChecked`: FEAT_MTE2 implemented,
and `SCTLR_EL1.ATA0` set for EL0, among others), which Kraken does not model, so it is taken to be this:
B2.12.5 makes a pair whose TagChecked properties differ CONSTRAINED UNPREDICTABLE, and treating every
difference in encoding as such a pair excludes no outcome Arm permits. -/
def BaseAddrExpr.tagChecked (mem : BaseAddrExpr) : Bool := mem.base != .SP

/-- The error of an exclusive outside memory (`exclusiveOutsideMemory`). -/
def exclusiveOutsideMemoryError : String := "Exclusive access outside memory is not modelled"

/-- An exclusive whose access is not all in memory (`mapped`): Kraken does not model it. Arm makes an
exclusive to a location the global monitor does not support generate an External abort or an
IMPLEMENTATION DEFINED MMU fault, or execute as a NOP, or as if Non-shareable with the local monitor
UNKNOWN, or leave its status UNKNOWN (B2.12.2), and which locations those are is defined by the system;
user code does not use exclusives on device memory. So every exclusive of a span that is partly or wholly
outside memory is this error, which a contract must exclude. -/
@[kstep] def exclusiveOutsideMemory : Effects := .unimplemented exclusiveOutsideMemoryError

/-- The error of an exclusive through a tagged pointer (`exclusiveTagged`). -/
def exclusiveTaggedError : String := "Exclusive access through a tagged pointer (top-byte-ignore) is not modelled"

/-- Whether `addr` is a tagged pointer: its top byte is not zero. -/
def tagged (addr : BitVec 64) : Bool := addr >>> 56 != 0

/-- An exclusive through a tagged pointer (`tagged`): Kraken does not model it, whatever memory holds.
Arm64 Linux gives EL0 data addresses top-byte-ignore (`TCR_EL1.TBI0`, the Arm ARM's `EffectiveTBI`), so
the hardware ignores their top byte, but Kraken models no top-byte-ignore: an address is the whole
register, for a plain load or store too, whose access through a tagged pointer is to that whole address.
The exclusives check it before memory, so that no byte that memory holds at a tagged address is
accessed. -/
@[kstep] def exclusiveTagged : Effects := .unimplemented exclusiveTaggedError

/-- A load-exclusive of `bytes` bytes at the address in `mem` (of a pair of registers if `pair`), with the
alignment checks of `interpLoad`, not through a tagged pointer (`exclusiveTagged`), of bytes in memory
(`exclusiveOutsideMemory`). It marks the monitor with its access, then `load` loads from the address
(`AArch64.SetExclusiveMonitors`, then `Mem`). -/
@[kstep] def BaseAddrExpr.interpLoadExclusive (mem : BaseAddrExpr) (s : MachineData) (bytes : Nat) (pair : Bool)
    (load : BitVec 64 → MachineData → Effects) : Effects :=
  mem.checkSPAlignment s (fun _unit =>
    let addr := mem.eval s
    if tagged addr then exclusiveTagged
    else if s.mapped addr bytes then
      checkAlignment addr bytes (fun _unit => load addr (s.reserve ⟨addr, bytes, pair, mem.tagChecked⟩))
    else exclusiveOutsideMemory)

/-- `s` with each of the `n` bytes from `addr` that is in memory UNKNOWN, with no access: data that a
store-exclusive leaves UNKNOWN (B2.12.5, or an UNKNOWN value it stores). Each moves to `unknownMem`, with
one of its values there, an `undefined` choice. -/
@[kstep] def MachineData.unknownAt (s : MachineData) (addr : BitVec 64) : Nat → (MachineData → Effects) → Effects
  | 0, k => k s
  | n + 1, k =>
    if s.mapped addr 1 then .undefined fun b : BitVec 8 =>
      { s with dmem := s.dmem.erase addr, unknownMem := s.unknownMem.insert addr ⟨b⟩ }.unknownAt (addr + 1) n k
    else s.unknownAt (addr + 1) n k

/-- A store-exclusive of the value `v` (an UNKNOWN value if `none`), of `bytes` bytes (of a pair of registers if `pair`), at `addr`,
after the check of `sp` (`BaseAddrExpr.interpStoreExclusive`), not through a tagged pointer
(`exclusiveTagged`), of bytes in memory (`exclusiveOutsideMemory`).
It writes its status to `status`: 0 if it stored, 1 if not. The order of checks (Arm ARM C6.2.450 STXR
and C6.2.449 STXP, "Aborts and alignment" and Operation), without FEAT_LSE2:
1. an UNKNOWN monitor is Open or still marked by its load-exclusive, an `undefined` choice;
2. the alignment of the access. A misaligned one that matches the monitor exactly would pass the
   monitor check, so it raises an Alignment fault. Otherwise it is IMPLEMENTATION DEFINED whether the
   fault is raised, and hardware differs, so it either faults or fails, an `undefined` choice. A
   misaligned store-exclusive never stores. Its status is 1 with the monitor Open, and UNKNOWN with a
   mismatched one, with UNKNOWN data as for an aligned one, and it checks its access or not, as for
   an aligned one;
3. with the monitor marked by a reservation that does not contain the store's bytes, the optional
   check of `AArch64_IsExclusiveVA` (J1.2.3.37-38), before translation and before the monitor is
   cleared: it may fail the store-exclusive early, with status 1 and the monitor still marked, an
   `undefined` choice;
4. the monitor. Arm makes it IMPLEMENTATION DEFINED whether a failing store-exclusive takes the Data
   Abort its access would, and whether aborts are detected before or after the check of the local
   monitor (C6.2.450 Operation, J1.2.3.37), and the monitor may have been cleared before that check. So
   wherever a store-exclusive may fail, it either checks its write permission first or fails without
   an access (with the status it would fail with), an `undefined` choice of `Access`:
   - Open: it fails;
   - marked by a load-exclusive of the same address, size, number of registers and TagChecked
     property (`tagChecked`): the environment's outcome, `exclusive_pass`: after the write permission,
     the store and status 0 (of UNKNOWN bytes, `unknownAt`, for an UNKNOWN value), or the failure. The
     outcome comes first, so that `Effects.run`, which takes the store, does not reach the choice of
     `Access`: a retry loop terminates whatever the registers;
   - of the same address and size, but another number of registers (B2.12.5.1, CONSTRAINED
     UNPREDICTABLE): an external Data Abort or an IMPLEMENTATION DEFINED MMU fault (`data_abort`), or it
     fails, or it passes and stores, an `undefined` choice of each; with another TagChecked property
     too, the outcomes of that mismatch instead of the last two;
   - of the same address, and another size or TagChecked property (B2.12.5, CONSTRAINED
     UNPREDICTABLE): it passes or fails, with an UNKNOWN status, and the block of the larger size at
     the address is UNKNOWN;
   - of another address (B2.12.5, CONSTRAINED UNPREDICTABLE): it passes or fails, with an UNKNOWN
     status. The data at the load-exclusive's access and at the store-exclusive's is UNKNOWN, and so is
     the monitor.
   The data is UNKNOWN whether it passes or fails, so the status is an UNKNOWN 32-bit value,
   independent of it, and the data is UNKNOWN with or without an access. With the access checked, only
   the store-exclusive's bytes require the write permission. The bytes become UNKNOWN where they are
   in memory (`unknownAt`), the load-exclusive's beyond the store-exclusive's without an access, and
   all of them without one when the access is not checked, even if they are not writable: that
   excludes no outcome Arm permits. UNKNOWN bytes stay UNKNOWN until stored to, each load of one taking
   a fresh value (`MachineData.unknownMem`). Every other outcome opens the monitor. -/
@[kstep] def MachineData.storeExclusiveAt (s : MachineData) (addr : BitVec 64) (status : RegOrZr .W32)
    (bytes : Nat) (pair tagChecked : Bool) {n : Nat} (v : Option (BitVec n)) (next : MachineData → Effects) : Effects :=
  let monitor := s.excl
  let s := { s with excl := .openAccess }
  let fail := s.setRegOrZr status 1#32 next
  let writable (ok : Effects) := require_access require_write_access addr (UInt64.ofNat bytes) fun _unit => ok
  -- Whether a store-exclusive that may fail fails without an access, or checks its access first, the
  -- write permission, taking the synchronous Data Abort that the access would cause (C6.2.450
  -- Operation).
  let checked (other : Effects) := .undefined fun
    | Access.check => writable other
    | .skip => other
  -- `AArch64_IsExclusiveVA` returning FALSE: status 1, the monitor still marked by `r`.
  let rejectOr (r : Reservation) (other : Effects) :=
    if r.addr.toNat ≤ addr.toNat && addr.toNat + bytes ≤ r.addr.toNat + r.bytes then other
    else .undefined fun reject : Bool =>
      if reject then { s with excl := .exclusiveAccess r }.setRegOrZr status 1#32 next else other
  -- The store, after its write permission, and status 0.
  let pass := writable <| match v with
    | some v => (s.write addr (Int.toBytes bytes v.toInt)).setRegOrZr status 0#32 next
    | none => s.unknownAt addr bytes (·.setRegOrZr status 0#32 next)
  -- After a mismatch with `r`: the monitor UNKNOWN after another address, else Open.
  let after (r : Reservation) : Monitor := if r.addr = addr then .openAccess else .unknown r
  let unknownStatus (s : MachineData) (r : Reservation) :=
    .undefined fun st : BitVec 32 => { s with excl := after r }.setRegOrZr status st next
  let faultOr (other : Effects) :=
    .undefined (fun fault : Bool => if fault then .alignment_fault addr bytes else other)
  -- Another address, size or TagChecked property. Whether it passes or fails, "The data at the address
  -- accessed by the LoadExcl, and at the address accessed by the StoreExcl, is UNKNOWN", "The block of
  -- data of the size of the larger of the transaction sizes ... is UNKNOWN", and "The data at the
  -- address accessed by the LoadExcl/StoreExcl pair is UNKNOWN" (B2.12.5), on every outcome that does
  -- not fault, with or without an access: the store-exclusive's bytes, then the load-exclusive's
  -- beyond them, then an UNKNOWN status.
  let mismatch (r : Reservation) :=
    rejectOr r <| checked <| s.unknownAt addr bytes fun s =>
      if r.addr = addr then s.unknownAt (addr + BitVec.ofNat 64 bytes) (r.bytes - bytes) (unknownStatus · r)
      else s.unknownAt r.addr r.bytes (unknownStatus · r)
  let misaligned (r : Reservation) :=
    if r = ⟨addr, bytes, pair, tagChecked⟩ then .alignment_fault addr bytes
    else faultOr (mismatch r)
  let aligned (r : Reservation) :=
    if r = ⟨addr, bytes, pair, tagChecked⟩ then
      -- Each failure is a free labelled choice, even of an uncontended retry loop. Arm requires that
      -- clearings of the monitor not delay forward progress indefinitely (B2.12.1.1), nor be
      -- systematically repeated so as to prevent it in finite time for at least one thread
      -- (B2.12.5). That is a liveness property: the contracts of blocks that retry state it as a
      -- rely, per invocation, that the labelled failure is taken only finitely often, rather than by
      -- restricting this step.
      .exclusive_pass fun ok => if ok then pass else checked fail
    else if r.addr = addr && r.bytes = bytes && r.pair != pair then
      -- Its passing or failing is within the UNKNOWN data of a TagChecked mismatch too.
      .undefined fun abort : Bool => if abort then .data_abort addr bytes else
        if r.tagChecked = tagChecked then .undefined fun ok : Bool => if ok then pass else checked fail
        else mismatch r
    else mismatch r
  let onMonitor (open_ : Effects) (marked : Reservation → Effects) : Effects := match monitor with
    | .openAccess => open_
    | .exclusiveAccess r => marked r
    | .unknown r => .undefined fun kept : Bool => if kept then marked r else open_
  if tagged addr then exclusiveTagged
  else if !s.mapped addr bytes then exclusiveOutsideMemory
  else if addr % BitVec.ofNat 64 bytes != 0#64 then onMonitor (faultOr (checked fail)) misaligned
  else onMonitor (checked fail) aligned

/-- A store-exclusive at the address in `mem` (`MachineData.storeExclusiveAt`), after `sp`'s alignment
with `sp` as the base (`CheckSPAlignment`, before the monitor). -/
@[kstep] def BaseAddrExpr.interpStoreExclusive (mem : BaseAddrExpr) (s : MachineData) (status : RegOrZr .W32)
    (bytes : Nat) (pair : Bool) {n : Nat} (v : BitVec n) (next : MachineData → Effects) : Effects :=
  mem.checkSPAlignment s (fun _unit =>
    s.storeExclusiveAt (mem.eval s) status bytes pair mem.tagChecked (some v) next)

/-- A CONSTRAINED UNPREDICTABLE register overlap (the `Constraint_UNDEF`, `Constraint_NOP` and
`Constraint_UNKNOWN` cases of the decode pseudocode, K1.2.17): the instruction is UNDEFINED, or executes as
a NOP, or does `other`, an `undefined` choice of each. -/
@[kstep] def MachineData.overlap (s : MachineData) (next : MachineData → Effects) (other : Effects) : Effects :=
  .undefined fun undef : Bool => if undef then .invalid_opcode else
    .undefined fun nop : Bool => if nop then next s else other

/-- Whether two registers are the same, `xzr` among them, whatever their widths. -/
def RegOrZr.same {w w' : RegWidth} : RegOrZr w → RegOrZr w' → Bool
  | .low a _, .low b _ => a == b

/-- Whether `r` is the base `b`, other than `sp`. -/
def RegOrZr.isBase {w : RegWidth} : RegOrZr w → RegOrSp .W64 → Bool
  | .low (.reg a) _, .low (.reg b) _ => a == b
  | _, _ => false

/-- A store-exclusive (`interpStoreExclusive`) with its CONSTRAINED UNPREDICTABLE register overlaps
(C6.2.449-452 decode): with the status register a transfer register (`dataOverlap`), the value stored is
UNKNOWN, so the bytes it stores are UNKNOWN memory; with the status register the base other than `sp`,
the address is UNKNOWN. Each overlap may instead make the instruction UNDEFINED or a NOP (`overlap`). -/
@[kstep] def BaseAddrExpr.interpStoreExclusiveOverlaps (mem : BaseAddrExpr) (s : MachineData)
    (status : RegOrZr .W32) (dataOverlap : Bool) (bytes : Nat) (pair : Bool) {n : Nat} (v : BitVec n)
    (next : MachineData → Effects) : Effects :=
  let store (v : Option (BitVec n)) :=
    if status.isBase mem.base then
      s.overlap next (.undefined fun addr : BitVec 64 =>
        s.storeExclusiveAt addr status bytes pair mem.tagChecked v next)
    else match v with
      | some v => mem.interpStoreExclusive s status bytes pair v next
      | none => mem.checkSPAlignment s (fun _unit =>
          s.storeExclusiveAt (mem.eval s) status bytes pair mem.tagChecked (n := n) none next)
  if dataOverlap then s.overlap next (store none) else store (some v)

theorem BaseAddrExpr.checkSPAlignment_ok (mem : BaseAddrExpr) (s : MachineData) (ok : Unit → Effects)
    (h : mem.base = .SP → s.regs.SP.toBitVec % 16#64 = 0#64) :
    mem.checkSPAlignment s ok = ok () := by
  rcases mem with ⟨⟨b, _⟩⟩
  cases b with
  | reg r => rfl
  | SP =>
    simp only [BaseAddrExpr.checkSPAlignment, Reg64s.getRegOrSp, RegOrSp.base, Reg64s.getRegOrSp64,
      BitVec.take, BitVec.extractLsb'_eq_self, h rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

/-- An aligned store-exclusive with the monitor open, not through a tagged pointer, at bytes in memory,
fails: without an access, or after the store's write permission, it writes status 1 and stores nothing. -/
@[simp] theorem BaseAddrExpr.interpStoreExclusive_of_openAccess (mem : BaseAddrExpr) (s : MachineData)
    (status : RegOrZr .W32) (bytes : Nat) (pair : Bool) {n : Nat} (v : BitVec n) (next : MachineData → Effects)
    (hsp : mem.base = .SP → s.regs.SP.toBitVec % 16#64 = 0#64) (hexcl : s.excl = .openAccess)
    (halign : mem.eval s % BitVec.ofNat 64 bytes = 0#64) (htag : tagged (mem.eval s) = false)
    (hmem : s.mapped (mem.eval s) bytes) :
    mem.interpStoreExclusive s status bytes pair v next =
      .undefined fun a : Access =>
        let fail := { s with excl := .openAccess }.setRegOrZr status 1#32 next
        match a with
        | .check => require_access require_write_access (mem.eval s) (UInt64.ofNat bytes) (fun _unit => fail)
        | .skip => fail := by
  rw [interpStoreExclusive, checkSPAlignment_ok mem s _ hsp, MachineData.storeExclusiveAt]
  have hmem' : ({ s with excl := .openAccess } : MachineData).mapped (mem.eval s) bytes := hmem
  cases s
  subst hexcl
  simp_all

@[kstep, simp] def CondCode.interp (cc : CondCode) (s : StatusFlags) : Bool := match cc with
  | .EQ => s.z
  | .NE => !s.z
  | .CS => s.c
  | .CC => !s.c
  | .MI => s.n
  | .PL => !s.n
  | .VS => s.v
  | .VC => !s.v
  | .HI => s.c && !s.z
  | .LS => !s.c || s.z
  | .GE => s.n == s.v
  | .LT => s.n != s.v
  | .GT => !s.z && s.n == s.v
  | .LE => s.z || s.n != s.v
  | .AL => true
  | .NV => true -- NV ("never") behaves the same as AL ("always") on AArch64

structure StatusFlags.from_result.Remaining where
  c : Bool
  v : Bool
  deriving Repr, BEq, DecidableEq

@[kstep, simp] def StatusFlags.from_result {w} (result : BitVec w) (f : from_result.Remaining) : StatusFlags :=
  { n := result.msb
    z := result == BitVec.zero _
    c := f.c
    v := f.v }

@[kstep, simp] def StatusFlags.adds {w} (res val1 val2 : BitVec w) : StatusFlags :=
  StatusFlags.from_result res {
    c := res.unsigned != val1.unsigned + val2.unsigned
    v := res.signed != val1.signed + val2.signed }

@[kstep, simp] def StatusFlags.subs {w} (res val1 val2 : BitVec w) : StatusFlags :=
  StatusFlags.from_result res {
    c := res.unsigned == val1.unsigned - val2.unsigned
    v := res.signed != val1.signed - val2.signed }

def StatusFlags.ofNat (nzcv : Nat) : StatusFlags :=
  { n := (nzcv &&& 8) != 0
    z := (nzcv &&& 4) != 0
    c := (nzcv &&& 2) != 0
    v := (nzcv &&& 1) != 0 }

@[kstep, simp] def maskOfLen {w : RegWidth} (len : Nat) : w.type :=
  if len >= w.bits then
    ~~~(0 : w.type)
  else
    ((1 : w.type) <<< len) - 1

@[kstep, simp] def evalUBFM {w : RegWidth} (src : w.type) (immr imms : Nat) : w.type :=
  let immr := immr % w.bits
  let imms := imms % w.bits
  if imms >= immr then
    let len := imms - immr + 1
    let field := (src >>> immr).take len
    field.zeroExtend w.bits
  else
    let len := imms + 1
    let pos := w.bits - immr
    let field := src.take len
    (field.zeroExtend w.bits) <<< pos

@[kstep, simp] def evalSBFM {w : RegWidth} (src : w.type) (immr imms : Nat) : w.type :=
  let immr := immr % w.bits
  let imms := imms % w.bits
  if imms >= immr then
    let len := imms - immr + 1
    let field := (src >>> immr).take len
    field.signExtend w.bits
  else
    let len := imms + 1
    let pos := w.bits - immr
    let field := src.take len
    (field.signExtend (w.bits - pos)).zeroExtend w.bits <<< pos

@[kstep, simp] def evalBFM {w : RegWidth} (dst src : w.type) (immr imms : Nat) : w.type :=
  let immr := immr % w.bits
  let imms := imms % w.bits
  if imms >= immr then
    let len := imms - immr + 1
    let mask : w.type := maskOfLen (w := w) len
    let field := (src >>> immr) &&& mask
    (dst &&& ~~~mask) ||| field
  else
    let len := imms + 1
    let pos := w.bits - immr
    let mask : w.type := (maskOfLen (w := w) len) <<< pos
    let field : w.type := (src &&& maskOfLen (w := w) len) <<< pos
    (dst &&& ~~~mask) ||| field

set_option maxHeartbeats 1000000
@[kstep] def Operation.interp [Labels] [PACFunction] [SymbolResolver]
  {w} (i : Operation w) (p : Std.Rco Int64) (s : MachineData)
  (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) : Effects :=
  match (generalizing := false) (motive := Operation w → Effects) i with
  | .LDR dst src => src.interpLoad s p (fun val s => s.setRegOrZr dst val next)
  | .STR src dst => dst.interpStore s p (s.regs.getRegOrZr src) next
  | .LDUR dst src => src.interpLoad s p (fun val s => s.setRegOrZr dst val next)
  | .STUR src dst => dst.interpStore s p (s.regs.getRegOrZr src) next
  -- TODO: Architecturally, the memory access ordering of LDP/STP is UNORDERED and can occur
  -- simultaneously as a 128-bit transaction or in any order on hardware. Here we model a specific
  -- sequential order (lower address first, then higher address), which does not necessarily reflect
  -- physical execution order on device memory. (Note: unpredictable cases like identical transfer
  -- registers in LDP or writeback conflicts are statically rejected during parsing).
  | .LDP dst1 dst2 src =>
    src.checkSPAlignment s (fun _unit =>
      let (addr, s') := src.eval s p
      s'.load addr w (fun val1 s'' =>
        s''.load (addr + w.bytesv) w (fun val2 s''' =>
          s'''.setRegOrZr dst1 val1 (fun s'''' =>
            s''''.setRegOrZr dst2 val2 next))))
  | .STP src1 src2 dst =>
    dst.checkSPAlignment s (fun _unit =>
      let val1 := s.regs.getRegOrZr src1
      let val2 := s.regs.getRegOrZr src2
      let (addr, s') := dst.eval s p
      s'.store addr val1 (fun s'' =>
        s''.store (addr + w.bytesv) val2 next))
  | .LDRB dst src =>
    src.interpLoad (w := .W8) s p (fun val s' =>
      s'.setRegOrZr dst (val.zeroExtend RegWidth.W32.bits) next)
  | .LDURB dst src =>
    src.interpLoad (w := .W8) s p (fun val s' =>
      s'.setRegOrZr dst (val.zeroExtend RegWidth.W32.bits) next)
  | .STRB src dst =>
    dst.interpStore (w := .W8) s p ((s.regs.getRegOrZr src).take MemWidth.W8.bits) next
  | .STURB src dst =>
    dst.interpStore (w := .W8) s p ((s.regs.getRegOrZr src).take MemWidth.W8.bits) next
  | .LDRSB dst src =>
    src.interpLoad (w := .W8) s p (fun val s' =>
      s'.setRegOrZr dst (val.signExtend w.bits) next)
  | .LDURSB dst src =>
    src.interpLoad (w := .W8) s p (fun val s' =>
      s'.setRegOrZr dst (val.signExtend w.bits) next)
  | .LDRH dst src =>
    src.interpLoad (w := .W16) s p (fun val s' =>
      s'.setRegOrZr dst (val.zeroExtend RegWidth.W32.bits) next)
  | .LDURH dst src =>
    src.interpLoad (w := .W16) s p (fun val s' =>
      s'.setRegOrZr dst (val.zeroExtend RegWidth.W32.bits) next)
  | .STRH src dst =>
    dst.interpStore (w := .W16) s p ((s.regs.getRegOrZr src).take MemWidth.W16.bits) next
  | .STURH src dst =>
    dst.interpStore (w := .W16) s p ((s.regs.getRegOrZr src).take MemWidth.W16.bits) next
  | .LDRSH dst src =>
    src.interpLoad (w := .W16) s p (fun val s' =>
      s'.setRegOrZr dst (val.signExtend w.bits) next)
  | .LDURSH dst src =>
    src.interpLoad (w := .W16) s p (fun val s' =>
      s'.setRegOrZr dst (val.signExtend w.bits) next)
  | .LDRSW dst src =>
    src.interpLoad (w := .W32) s p (fun val s' =>
      s'.setRegOrZr dst (val.signExtend RegWidth.W64.bits) next)
  | .LDURSW dst src =>
    src.interpLoad (w := .W32) s p (fun val s' =>
      s'.setRegOrZr dst (val.signExtend RegWidth.W64.bits) next)
  | .LDPSW dst1 dst2 src =>
    src.checkSPAlignment s (fun _unit =>
      let (addr, s') := src.eval s p
      s'.load addr .W32 (fun val1 s'' =>
        s''.load (addr + MemWidth.W32.bytesv) .W32 (fun val2 s''' =>
          s'''.setRegOrZr dst1 (val1.signExtend RegWidth.W64.bits) (fun s'''' =>
            s''''.setRegOrZr dst2 (val2.signExtend RegWidth.W64.bits) next))))
  | .ATOMIC op _ src dst mem =>
    mem.interpAtomicOp (w := w) s op (s.regs.getRegOrZr src) (fun old s' => s'.setRegOrZr dst old next)
  | .ATOMICB op _ src dst mem =>
    mem.interpAtomicOp (w := .W8) s op ((s.regs.getRegOrZr src).take MemWidth.W8.bits) (fun old s' =>
      s'.setRegOrZr dst (old.zeroExtend RegWidth.W32.bits) next)
  | .ATOMICH op _ src dst mem =>
    mem.interpAtomicOp (w := .W16) s op ((s.regs.getRegOrZr src).take MemWidth.W16.bits) (fun old s' =>
      s'.setRegOrZr dst (old.zeroExtend RegWidth.W32.bits) next)
  | .CAS _ cmp new mem =>
    mem.interpCAS (w := w) s (s.regs.getRegOrZr cmp) (s.regs.getRegOrZr new) (fun old s' =>
      s'.setRegOrZr cmp old next)
  | .CASB _ cmp new mem =>
    mem.interpCAS (w := .W8) s ((s.regs.getRegOrZr cmp).take MemWidth.W8.bits)
      ((s.regs.getRegOrZr new).take MemWidth.W8.bits) (fun old s' =>
        s'.setRegOrZr cmp (old.zeroExtend RegWidth.W32.bits) next)
  | .CASH _ cmp new mem =>
    mem.interpCAS (w := .W16) s ((s.regs.getRegOrZr cmp).take MemWidth.W16.bits)
      ((s.regs.getRegOrZr new).take MemWidth.W16.bits) (fun old s' =>
        s'.setRegOrZr cmp (old.zeroExtend RegWidth.W32.bits) next)
  | .CASP _ cmp1 cmp2 new1 new2 mem =>
    mem.interpCASP (w := w) s (s.regs.getRegOrZr cmp1) (s.regs.getRegOrZr cmp2)
      (s.regs.getRegOrZr new1) (s.regs.getRegOrZr new2) (fun old1 old2 s' =>
        s'.setRegOrZr cmp1 old1 (fun s'' => s''.setRegOrZr cmp2 old2 next))
  | .LDAR dst src | .LDAPR dst src =>
    src.interpLoad (w := w) s (fun val s' => s'.setRegOrZr dst val next)
  | .LDARB dst src | .LDAPRB dst src =>
    src.interpLoad (w := .W8) s (fun val s' =>
      s'.setRegOrZr dst (val.zeroExtend RegWidth.W32.bits) next)
  | .LDARH dst src | .LDAPRH dst src =>
    src.interpLoad (w := .W16) s (fun val s' =>
      s'.setRegOrZr dst (val.zeroExtend RegWidth.W32.bits) next)
  | .STLR src dst => dst.interpStore (w := w) s (s.regs.getRegOrZr src) next
  | .STLRB src dst =>
    dst.interpStore (w := .W8) s ((s.regs.getRegOrZr src).take MemWidth.W8.bits) next
  | .STLRH src dst =>
    dst.interpStore (w := .W16) s ((s.regs.getRegOrZr src).take MemWidth.W16.bits) next
  | .LDXR dst src | .LDAXR dst src =>
    src.interpLoadExclusive s w.bytes false (fun addr s' =>
      s'.load addr w (fun val s'' => s''.setRegOrZr dst val next))
  | .LDXRB dst src | .LDAXRB dst src =>
    src.interpLoadExclusive s 1 false (fun addr s' =>
      s'.load addr .W8 (fun val s'' => s''.setRegOrZr dst (val.zeroExtend RegWidth.W32.bits) next))
  | .LDXRH dst src | .LDAXRH dst src =>
    src.interpLoadExclusive s 2 false (fun addr s' =>
      s'.load addr .W16 (fun val s'' => s''.setRegOrZr dst (val.zeroExtend RegWidth.W32.bits) next))
  | .LDXP dst1 dst2 src | .LDAXP dst1 dst2 src =>
    -- One reservation and one alignment check of the whole pair, the first register's half at the lower
    -- address. Without FEAT_LSE2, `Mem` (J1.2.3.115) makes an aligned access of a pair of 64-bit
    -- quantities (`ispair = elsize == 64`, C6.2.265 and C6.2.196) two single-copy atomic reads, the
    -- lower address first, and one of a pair of 32-bit quantities a single read. Only a device could
    -- tell the two reads from one, and an exclusive is of memory (`exclusiveOutsideMemory`), so this
    -- is the pseudocode's structure, not an observable difference.
    let load (k : w.type → w.type → MachineData → Effects) :=
      src.interpLoadExclusive s w.pair.bytes true fun addr s' =>
        if w = .W64 then s'.load addr w fun v1 s'' => s''.load (addr + w.bytesv) w fun v2 => k v1 v2
        else s'.load addr w.pair fun v => k (v.extractLsb' 0 w.bits) (v.extractLsb' w.bits w.bits)
    if dst1.same dst2 then
      -- CONSTRAINED UNPREDICTABLE (C6.2.265 decode): after the load, the register UNKNOWN
      -- (`X{datasize}(t) = ARBITRARY`).
      s.overlap next (load fun _ _ s'' => match dst1 with
        | .low r _ => .undefined fun v : BitVec 64 => s''.setRegOrZr (.low r .W64) v next)
    else load fun val1 val2 s'' => s''.setRegOrZr dst1 val1 (·.setRegOrZr dst2 val2 next)
  | .STXR st src dst | .STLXR st src dst =>
    let val := s.regs.getRegOrZr src
    dst.interpStoreExclusiveOverlaps s st (st.same src) w.bytes false val next
  | .STXRB st src dst | .STLXRB st src dst =>
    let val := (s.regs.getRegOrZr src).take MemWidth.W8.bits
    dst.interpStoreExclusiveOverlaps s st (st.same src) 1 false val next
  | .STXRH st src dst | .STLXRH st src dst =>
    let val := (s.regs.getRegOrZr src).take MemWidth.W16.bits
    dst.interpStoreExclusiveOverlaps s st (st.same src) 2 false val next
  | .STXP st src1 src2 dst | .STLXP st src1 src2 dst =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    -- One access of the pair (`ispair = FALSE`, C6.2.449 and C6.2.409), single-copy atomic when it
    -- stores.
    dst.interpStoreExclusiveOverlaps s st (st.same src1 || st.same src2) w.pair.bytes true (val2 ++ val1) next
  | .ADD_e dst src1 src2 =>
    let val1 := s.regs.getRegOrSp src1
    let val2 := src2.interp s.regs p
    let res := val1 + val2
    s.setRegOrSp dst res next
  | .ADD_s dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := src2.interp s.regs p
    let res := val1 + val2
    s.setRegOrZr dst res next
  | .ADDS_e dst src1 src2 =>
    let val1 := s.regs.getRegOrSp src1
    let val2 := src2.interp s.regs p
    let res := val1 + val2
    { s with status := StatusFlags.adds res val1 val2 }.setRegOrZr dst res next
  | .ADDS_s dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := src2.interp s.regs p
    let res := val1 + val2
    { s with status := StatusFlags.adds res val1 val2 }.setRegOrZr dst res next
  | .SUB_e dst src1 src2 =>
    let val1 := s.regs.getRegOrSp src1
    let val2 := src2.interp s.regs p
    let res := val1 - val2
    s.setRegOrSp dst res next
  | .SUB_s dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := src2.interp s.regs p
    let res := val1 - val2
    s.setRegOrZr dst res next
  | .SUBS_e dst src1 src2 =>
    let val1 := s.regs.getRegOrSp src1
    let val2 := src2.interp s.regs p
    let res := val1 - val2
    { s with status := StatusFlags.subs res val1 val2 }.setRegOrZr dst res next
  | .SUBS_s dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := src2.interp s.regs p
    let res := val1 - val2
    { s with status := StatusFlags.subs res val1 val2 }.setRegOrZr dst res next
  | .ADC dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let carry : w.type := s.status.c
    let res := val1 + val2 + carry
    s.setRegOrZr dst res next
  | .ADCS dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let carry : w.type := s.status.c
    let res := val1 + val2 + carry
    let carry_int : Int := if s.status.c then 1 else 0
    let status := StatusFlags.from_result res {
      c := res.unsigned != val1.unsigned + val2.unsigned + carry_int
      v := res.signed != val1.signed + val2.signed + carry_int }
    { s with status }.setRegOrZr dst res next
  | .SBC dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let borrow : w.type := !s.status.c
    let res := val1 - val2 - borrow
    s.setRegOrZr dst res next
  | .SBCS dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let borrow : w.type := !s.status.c
    let res := val1 - val2 - borrow
    let borrow_int : Int := if s.status.c then 0 else 1
    let status := StatusFlags.from_result res {
      c := val1.unsigned >= val2.unsigned + borrow_int
      v := res.signed != val1.signed - val2.signed - borrow_int }
    { s with status }.setRegOrZr dst res next
  | .MADD dst src1 src2 src3 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let val3 := s.regs.getRegOrZr src3
    let res := val1 * val2 + val3
    s.setRegOrZr dst res next
  | .MSUB dst src1 src2 src3 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let val3 := s.regs.getRegOrZr src3
    let res := val3 - val1 * val2
    s.setRegOrZr dst res next
  | .SMULH dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let prod := val1.signed * val2.signed
    let res := (BitVec.ofInt (RegWidth.W64.bits + RegWidth.W64.bits) prod).extractLsb' RegWidth.W64.bits RegWidth.W64.bits
    s.setRegOrZr dst res next
  | .UMULH dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let prod := val1.unsigned * val2.unsigned
    let res := (BitVec.ofInt (RegWidth.W64.bits + RegWidth.W64.bits) prod).extractLsb' RegWidth.W64.bits RegWidth.W64.bits
    s.setRegOrZr dst res next
  | .SDIV dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let res := if val2 == 0 then (0 : w.type) else val1.sdiv val2
    s.setRegOrZr dst res next
  | .UDIV dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let res := if val2 == 0 then (0 : w.type) else val1 / val2
    s.setRegOrZr dst res next
  | .SMADDL dst src1 src2 src3 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let val3 := s.regs.getRegOrZr src3
    let res := BitVec.ofInt RegWidth.W64.bits (val1.signed * val2.signed + val3.signed)
    s.setRegOrZr dst res next
  | .UMADDL dst src1 src2 src3 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let val3 := s.regs.getRegOrZr src3
    let res := BitVec.ofInt RegWidth.W64.bits (val1.unsigned * val2.unsigned + val3.unsigned)
    s.setRegOrZr dst res next
  | .SMSUBL dst src1 src2 src3 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let val3 := s.regs.getRegOrZr src3
    let res := BitVec.ofInt RegWidth.W64.bits (val3.signed - val1.signed * val2.signed)
    s.setRegOrZr dst res next
  | .UMSUBL dst src1 src2 src3 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let val3 := s.regs.getRegOrZr src3
    let res := BitVec.ofInt RegWidth.W64.bits (val3.unsigned - val1.unsigned * val2.unsigned)
    s.setRegOrZr dst res next
  | .AND_i dst src1 imm =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := BitVec.ofInt w.bits (Int64.toInt (imm.interp! p))
    let res := val1 &&& val2
    s.setRegOrSp dst res next
  | .AND_s dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := src2.interp s.regs p
    let res := val1 &&& val2
    s.setRegOrZr dst res next
  | .ANDS_i dst src1 imm =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := BitVec.ofInt w.bits (Int64.toInt (imm.interp! p))
    let res := val1 &&& val2
    let flags := StatusFlags.from_result res { c := false, v := false }
    { s with status := flags }.setRegOrZr dst res next
  | .ANDS_s dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := src2.interp s.regs p
    let res := val1 &&& val2
    let flags := StatusFlags.from_result res { c := false, v := false }
    { s with status := flags }.setRegOrZr dst res next
  | .ORR_i dst src1 imm =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := BitVec.ofInt w.bits (Int64.toInt (imm.interp! p))
    let res := val1 ||| val2
    s.setRegOrSp dst res next
  | .ORR_s dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := src2.interp s.regs p
    let res := val1 ||| val2
    s.setRegOrZr dst res next
  | .ORN_s dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := src2.interp s.regs p
    let res := val1 ||| ~~~val2
    s.setRegOrZr dst res next
  | .EOR_i dst src1 imm =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := BitVec.ofInt w.bits (Int64.toInt (imm.interp! p))
    let res := val1 ^^^ val2
    s.setRegOrSp dst res next
  | .EOR_s dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := src2.interp s.regs p
    let res := val1 ^^^ val2
    s.setRegOrZr dst res next
  | .BIC_s dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := src2.interp s.regs p
    let res := val1 &&& ~~~val2
    s.setRegOrZr dst res next
  | .EON_s dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := src2.interp s.regs p
    let res := val1 ^^^ ~~~val2
    s.setRegOrZr dst res next
  | .BICS_s dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := src2.interp s.regs p
    let res := val1 &&& ~~~val2
    let status' := StatusFlags.from_result res { c := false, v := false }
    { s with status := status' }.setRegOrZr dst res next
  | .BFM dst src immr imms =>
    let val_dst := s.regs.getRegOrZr dst
    let val_src := s.regs.getRegOrZr src
    let res := evalBFM val_dst val_src immr imms
    s.setRegOrZr dst res next
  | .SBFM dst src immr imms =>
    let val_src := s.regs.getRegOrZr src
    let res := evalSBFM val_src immr imms
    s.setRegOrZr dst res next
  | .UBFM dst src immr imms =>
    let val_src := s.regs.getRegOrZr src
    let res := evalUBFM val_src immr imms
    s.setRegOrZr dst res next
  | .CLZ dst src =>
    let val := s.regs.getRegOrZr src
    s.setRegOrZr dst val.clz next
  | .CLS dst src =>
    let val := s.regs.getRegOrZr src
    let res := (if val.msb then (~~~val).clz else val.clz) - 1#w.bits
    s.setRegOrZr dst res next
  | .RBIT dst src =>
    let val := s.regs.getRegOrZr src
    s.setRegOrZr dst val.reverse next
  | .REV dst src =>
    let val := s.regs.getRegOrZr src
    let res : w.type := match w, val with
      | .W32, v =>
        let step1 := ((v &&& 0x00FF00FF#32) <<< 8) ||| ((v &&& 0xFF00FF00#32) >>> 8)
        ((step1 &&& 0x0000FFFF#32) <<< 16) ||| ((step1 &&& 0xFFFF0000#32) >>> 16)
      | .W64, v =>
        let step1 := ((v &&& 0x00FF00FF00FF00FF#64) <<< 8) ||| ((v &&& 0xFF00FF00FF00FF00#64) >>> 8)
        let step2 := ((step1 &&& 0x0000FFFF0000FFFF#64) <<< 16) ||| ((step1 &&& 0xFFFF0000FFFF0000#64) >>> 16)
        ((step2 &&& 0x00000000FFFFFFFF#64) <<< 32) ||| ((step2 &&& 0xFFFFFFFF00000000#64) >>> 32)
    s.setRegOrZr dst res next
  | .REV16 dst src =>
    let val := s.regs.getRegOrZr src
    let res := ((val &&& 0x00FF00FF00FF00FF#w.bits) <<< 8) ||| ((val &&& 0xFF00FF00FF00FF00#w.bits) >>> 8)
    s.setRegOrZr dst res next
  | .REV32 dst src =>
    let val := s.regs.getRegOrZr src
    let step1 := ((val &&& 0x00FF00FF00FF00FF#64) <<< 8) ||| ((val &&& 0xFF00FF00FF00FF00#64) >>> 8)
    let res := ((step1 &&& 0x0000FFFF0000FFFF#64) <<< 16) ||| ((step1 &&& 0xFFFF0000FFFF0000#64) >>> 16)
    s.setRegOrZr dst res next
  | .EXTR dst src1 src2 lsb =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let lsb := lsb % w.bits
    let res := if lsb == 0 then val2 else (val1 <<< (w.bits - lsb)) ||| (val2 >>> lsb)
    s.setRegOrZr dst res next
  | .MOVZ dst imm shift =>
    let val16 := (BitVec.ofInt w.bits (Int64.toInt (imm.interp! p))) &&& 0xFFFF#w.bits
    let res := val16 <<< shift.toNat
    s.setRegOrZr dst res next
  | .MOVK dst imm shift =>
    let oldVal := s.regs.getRegOrZr dst
    let mask := ~~~(0xFFFF#w.bits <<< shift.toNat)
    let val16 := (BitVec.ofInt w.bits (Int64.toInt (imm.interp! p))) &&& 0xFFFF#w.bits
    let res := (oldVal &&& mask) ||| (val16 <<< shift.toNat)
    s.setRegOrZr dst res next
  | .MOVN dst imm shift =>
    let val16 := (BitVec.ofInt w.bits (Int64.toInt (imm.interp! p))) &&& 0xFFFF#w.bits
    let res := ~~~(val16 <<< shift.toNat)
    s.setRegOrZr dst res next
  | .LSLV dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let shift := val2.toNat % w.bits
    let res := val1 <<< shift
    s.setRegOrZr dst res next
  | .LSRV dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let shift := val2.toNat % w.bits
    let res := val1.ushiftRight shift
    s.setRegOrZr dst res next
  | .ASRV dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let shift := val2.toNat % w.bits
    let res := val1.sshiftRight shift
    s.setRegOrZr dst res next
  | .RORV dst src1 src2 =>
    let val1 := s.regs.getRegOrZr src1
    let val2 := s.regs.getRegOrZr src2
    let shift := val2.toNat % w.bits
    let res := val1.rotateRight shift
    s.setRegOrZr dst res next
  | .CSEL dst src1 src2 cond =>
    let val := if cond.interp s.status then s.regs.getRegOrZr src1 else s.regs.getRegOrZr src2
    s.setRegOrZr dst val next
  | .CSINC dst src1 src2 cond =>
    let val := if cond.interp s.status then s.regs.getRegOrZr src1 else s.regs.getRegOrZr src2 + 1#w.bits
    s.setRegOrZr dst val next
  | .CSINV dst src1 src2 cond =>
    let val := if cond.interp s.status then s.regs.getRegOrZr src1 else ~~~(s.regs.getRegOrZr src2)
    s.setRegOrZr dst val next
  | .CSNEG dst src1 src2 cond =>
    let val := if cond.interp s.status then s.regs.getRegOrZr src1 else -(s.regs.getRegOrZr src2)
    s.setRegOrZr dst val next
  | .CCMP_reg src1 src2 nzcv cond =>
    let status' := if cond.interp s.status then
        let val1 := s.regs.getRegOrZr src1
        let val2 := s.regs.getRegOrZr src2
        let res := val1 - val2
        StatusFlags.subs res val1 val2
      else
        StatusFlags.ofNat nzcv
    next { s with status := status' }
  | .CCMP_imm src1 imm nzcv cond =>
    let status' := if cond.interp s.status then
        let val1 := s.regs.getRegOrZr src1
        let val2 := BitVec.ofNat w.bits imm
        let res := val1 - val2
        StatusFlags.subs res val1 val2
      else
        StatusFlags.ofNat nzcv
    next { s with status := status' }
  | .CCMN_reg src1 src2 nzcv cond =>
    let status' := if cond.interp s.status then
        let val1 := s.regs.getRegOrZr src1
        let val2 := s.regs.getRegOrZr src2
        let res := val1 + val2
        StatusFlags.adds res val1 val2
      else
        StatusFlags.ofNat nzcv
    next { s with status := status' }
  | .CCMN_imm src1 imm nzcv cond =>
    let status' := if cond.interp s.status then
        let val1 := s.regs.getRegOrZr src1
        let val2 := BitVec.ofNat w.bits imm
        let res := val1 + val2
        StatusFlags.adds res val1 val2
      else
        StatusFlags.ofNat nzcv
    next { s with status := status' }
  | .ADR dst target =>
    let val := match target with
      | .int64 imm => BitVec.ofInt 64 (Int64.toInt p.lower + Int64.toInt imm)
      | _ => BitVec.ofInt 64 (Int64.toInt (target.interp! p))
    s.setRegOrZr dst val next
  | .ADRP dst target =>
    let val := match target with
      | .int64 imm => BitVec.ofInt 64 (Int64.toInt p.lower + Int64.toInt imm)
      | _ => BitVec.ofInt 64 (Int64.toInt (target.interp! p))
    s.setRegOrZr dst (val &&& ~~~0xFFF#64) next
  | .B target =>
    jmp (target.evalBranchTarget p) s
  | .B_cond cond target =>
    if cond.interp s.status then
      jmp (target.evalBranchTarget p) s
    else
      next s
  | .BL target =>
    let lr_val := BitVec.ofInt 64 (Int64.toInt p.upper)
    s.setRegOrZr RegOrZr.X30 lr_val (fun s' => jmp (target.evalBranchTarget p) s')
  | .BLR target =>
    let lr_val := BitVec.ofInt 64 (Int64.toInt p.upper)
    let target_val := Int64.ofInt (s.regs.getRegOrZr target).signed
    s.setRegOrZr RegOrZr.X30 lr_val (fun s' => jmp target_val s')
  | .BR target =>
    let target_val := Int64.ofInt (s.regs.getRegOrZr target).signed
    jmp target_val s
  | .RET target =>
    let target_val := Int64.ofInt (s.regs.getRegOrZr target).signed
    jmp target_val s
  | .RETA key =>
    match s.pauth with
    | none => .invalid_opcode
    | some pa =>
      match pa.auth key true (s.regs.getRegOrZr .X30) (s.regs.getRegOrSp .SP) with
      | some v => jmp (Int64.ofInt (pa.branchAddr v).signed) s
      | none => .pac_fail
  | .CBZ reg target =>
    let val := s.regs.getRegOrZr reg
    if val == 0 then
      jmp (target.evalBranchTarget p) s
    else
      next s
  | .CBNZ reg target =>
    let val := s.regs.getRegOrZr reg
    if val != 0 then
      jmp (target.evalBranchTarget p) s
    else
      next s
  | .TBZ reg bit target =>
    let val := s.regs.getRegOrZr reg
    if val.getLsbD bit == false then
      jmp (target.evalBranchTarget p) s
    else
      next s
  | .TBNZ reg bit target =>
    let val := s.regs.getRegOrZr reg
    if val.getLsbD bit == true then
      jmp (target.evalBranchTarget p) s
    else
      next s
  | .NOP => next s
  | .PRFM _ _ => next s
  | .DMB _ => next s
  | .CLREX => next { s with excl := .openAccess }
  | .BTI _ => next s
  | .PACISP key =>
    match s.pauth with
    | none => next s
    | some pa => s.setRegOrZr .X30 (pa.sign key (s.regs.getRegOrZr .X30) (s.regs.getRegOrSp .SP)) next
  | .AUTISP key =>
    match s.pauth with
    | none => next s
    | some pa =>
      match pa.auth key false (s.regs.getRegOrZr .X30) (s.regs.getRegOrSp .SP) with
      | some v => s.setRegOrZr .X30 v next
      | none => .pac_fail
  | .MRS dst .TPIDR_EL0 => s.setRegOrZr dst s.tpidrEL0.toBitVec next
  | .BRK imm => .breakpoint imm
  | .UDF _ => .invalid_opcode

@[kstep] def Instr.interp [Labels] [PACFunction] [SymbolResolver]
  (i : Instr) (s : MachineData) (p : Std.Rco Int64)
  (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) : Effects :=
  require_exec_access p (fun _unit =>
    Operation.interp (w := i.operation_size) i.operation p s next jmp)

@[kstep] def Directive.interp [Labels] [PACFunction] [SymbolResolver]
  (d : Directive) (s : MachineData) (p : Std.Rco Int64)
  (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) : Effects :=
  match d with
  | .label _ => next s
  | .instr i => i.interp s p next jmp
  | .byteArray bs =>
    if bs.isEmpty then next s
    else .unimplemented s!"Unimplemented: execution reached data block at {p.1}"
  | .word 0 _ => next s
  | .word _ _ => .unimplemented s!"Unimplemented: execution reached data word at {p.1}"

def Directives.interp [Labels] [PACFunction] [SymbolResolver]
  (ds : List (Kraken.Sized Directive)) (s : MachineData) (pc : Int64)
  (ret : Int64 → MachineData → Effects) : Effects :=
  match ds with
  | [] => ret pc s
  | {directive, size := sz} :: ds =>
    directive.interp s (.mk pc (pc+.ofNat sz)) (jmp:=ret) (next := (fun s =>
    interp ds s (pc+.ofNat sz) ret))

open Kraken (Layout WellFormedLayout)

theorem inert_of_size_zero {prog : Program} [layout : Layout prog] [Labels] [PACFunction] [SymbolResolver] {i : Nat} {d : Directive}
    (hd : prog[i]? = some d) (hz : layout.size i = 0) (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    d.interp s p next jmp = next s := by
  unfold Kraken.Layout.size at hz
  rw [hd] at hz
  cases d with
  | instr _ => exact absurd hz (Nat.ne_of_gt (layout.instrSize_pos i))
  | label _ => rfl
  | byteArray bs => simp [Directive.interp, ByteArray.isEmpty, show bs.size = 0 from hz]
  | word bytes _ => simp [Directive.interp, show bytes = 0 from hz]

def Executable.directivesFromLabel (e : Executable) (l : Label) : List (Kraken.Sized Directive) :=
  e.program.dropWhile (·.directive != .label l)

def Executable.step [PACFunction] [SymbolResolver] (e : Executable) (s : MachineState) (ret : MachineState → Effects) : Effects :=
  let := e.labels
  Directives.interp (e.directivesAtAddress s.pc) s.data s.pc (fun pc s => ret ⟨s, pc⟩)

-- -- Concrete evaluators for expedient testing

partial def Executable.eval [PACFunction] [SymbolResolver] (e : Executable) (s : MachineState) (until_ : MachineState → Bool) : Except String (MachineState) :=
  if until_ s then .ok s else do
    let s' ← (Executable.step e s .done).run (hash s.1.regs)
    eval e s' until_

/-- `eval`, with the outcomes of the store-exclusives that reach `Effects.exclusive_pass` taken in order from
`outs`: the final state and the outcomes left. Running out of outcomes is an error
(`Effects.noOutcomeLeft`). The other choices (`undefined`) are resolved by `choose`, by default as `eval`
does. -/
partial def Executable.evalWith [PACFunction] [SymbolResolver] (e : Executable) (outs : List Bool) (s : MachineState) (until_ : MachineState → Bool)
    (choose : MachineState → UInt64 := fun s => hash s.1.regs) : Except String (MachineState × List Bool) :=
  if until_ s then .ok (s, outs) else do
    let (s', outs) ← (Executable.step e s .done).runWith (choose s) outs
    evalWith e outs s' until_ choose

def Instr.fakeSize (_ : Instr) : Nat := 4

def Program.fakeLayout (prog : Program) : Executable :=
  let h := hash prog;
  let layout : Layout prog := {
    start := h.toInt64<<<16
    instrSize i := match prog[i]? with
      | some (.instr instr) => instr.fakeSize
      | _ => 4
    instrSize_pos i := by grind [Instr.fakeSize]
  }
  layout.apply prog

abbrev eval (prog : Program) [layout : Layout prog] [PACFunction] [SymbolResolver] := Executable.eval prog.toExecutable

/-- info: Except.ok 58 -/
#guard_msgs in
#eval
  let prog := [
    .label "main",
    .instr ⟨.W64, .LDR .X1 (.addr { base := .SP, off := 0 })⟩,
    .instr ⟨.W64, .ADD_e .X1 .X1 0x10⟩,
    .instr ⟨.W64, .STR .X1 { base := .SP, off := 0 }⟩,
    .instr ⟨.W64, .LDR .X2 (.addr { base := .SP, off := 0 })⟩]
  let exe := Program.fakeLayout prog
  let := exe.labels
  let := PACFunction.unimplemented
  let := SymbolResolver.empty
  let start := label! "main"
  let data : MachineData := { dmem := Mem.storeInt {} 0x100 8 42, regs := {SP := 0x100} }
  (Executable.eval exe {data, pc := start} (fun st => st.pc = exe.addrOf prog.length)).bind (fun s => .ok s.1.regs.X2)

/-- info: Except.ok (42, 264) -/
#guard_msgs in
#eval
  let prog := [
    .label "main",
    .instr ⟨.W64, .LDR .X1 (.addr { base := .SP, off := .imm { imm := 8, index := some .Pre } })⟩ ]
  let exe := Program.fakeLayout prog
  let := exe.labels
  let := PACFunction.unimplemented
  let := SymbolResolver.empty
  let start := label! "main"
  let data : MachineData := { dmem := Mem.storeInt {} 0x108 8 42, regs := { SP := 0x100 } }
  (Executable.eval exe {data, pc := start} (fun st => st.pc = exe.addrOf prog.length)).bind (fun s => .ok (s.1.regs.X1, s.1.regs.SP))

/-- info: Except.ok (42, 264) -/
#guard_msgs in
#eval
  let prog := [
    .label "main",
    .instr ⟨.W64, .STR .X1 { base := .SP, off := .imm { imm := 8, index := some .Post } }⟩ ]
  let exe := Program.fakeLayout prog
  let := exe.labels
  let := PACFunction.unimplemented
  let := SymbolResolver.empty
  let start := label! "main"
  let data : MachineData := { dmem := Mem.storeInt {} 0x100 8 0, regs := { SP := 0x100, X1 := 42 } }
  (Executable.eval exe {data, pc := start} (fun st => st.pc = exe.addrOf prog.length)).bind (fun s =>
    match Mem.loadInt s.1.dmem 0x100 8 with
    | some v => .ok (v, s.1.regs.SP)
    | none => .error "Memory store failed"
  )

end Kraken.AArch64
