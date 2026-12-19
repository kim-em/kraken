module

public import Kraken.Layout
public import Kraken.Mem

@[expose] public section

namespace Kraken

class NondetSupportingType (α : Type) where
  from_hash : UInt64 → α
  /-- Whether `from_hash 0` and `from_hash (-1)` are all the values of `α`, as for `Bool`, so that a tool
  can enumerate every resolution of a choice of `α`. A choice of another type is an UNKNOWN value; for
  `BitVec n` with `n ≤ 64`, `from_hash 0` and `from_hash (-1)` are all zeros and all ones. -/
  enumerated : Bool := false

instance {n : Nat} : NondetSupportingType (BitVec n) where
  from_hash h := h.toBitVec.setWidth n

instance : NondetSupportingType Bool where
  from_hash h := h % 2 != 0
  enumerated := true

abbrev AddressBound := Fin (UInt64.size + 1)

inductive Effects (Data : Type)
  | done (a : MachineState Data)
  | unimplemented (msg : String)
  | gp_unaligned (addr : BitVec 64) (w : Nat)
  | divide_error
  | invalid_opcode
  | halt
  | unaligned_sp (sp : BitVec 64)
  /-- An AArch64 Alignment fault (a Data Abort): an access of `bytes` bytes at `addr`, which must be a
  multiple of `bytes`. -/
  | alignment_fault (addr : BitVec 64) (bytes : Nat)
  /-- An AArch64 Data Abort other than an Alignment fault, on an access of `bytes` bytes at `addr`: an
  external abort, or an IMPLEMENTATION DEFINED MMU fault. -/
  | data_abort (addr : BitVec 64) (bytes : Nat)
  | breakpoint (imm : BitVec 16)
  | pac_fail
  | nonmem_load (dmem : DataMem) (addr : BitVec 64) (bits : Nat)
      (ret : BitVec bits → DataMem → Effects Data)
  | nonmem_store (dmem : DataMem) (addr : BitVec 64) {bits : Nat}
      (v : BitVec bits) (ret : DataMem → Effects Data)
  | undefined {α : Type} [NondetSupportingType α] (ret : α → Effects Data)
  /-- The outcome of an AArch64 store-exclusive that may pass: `true` when the store is performed
  (status 0), `false` when it is not (status 1). The environment chooses it (interrupts, other
  observers, the global monitor), so it is a labelled choice, which `Effects.runWith` resolves
  from a given list of outcomes. `Effects.run` takes `true`, the store, whatever its hash, so that a
  retry loop terminates. -/
  | exclusive_pass (ret : Bool → Effects Data)
  | require_read_access (span : Std.Rco AddressBound) (ok : Unit → Effects Data)
  | require_write_access (span : Std.Rco AddressBound) (ok : Unit → Effects Data)
  | require_exec_access (p : Std.Rco Int64) (ok : Unit → Effects Data)

def require_access {Data : Type}
    (access : Std.Rco AddressBound → (Unit → Effects Data) → Effects Data)
    (addr : BitVec 64) (bytes : UInt64) (ok : Unit → Effects Data) : Effects Data :=
  let start : AddressBound := addr.toFin.castSucc
  let stop := start.val + bytes.toNat
  if h : stop ≤ UInt64.size then
    access ⟨start, ⟨stop, Nat.lt_succ_of_le h⟩⟩ ok
  else
    access ⟨start, Fin.last UInt64.size⟩ fun () =>
      access ⟨0, ⟨stop - UInt64.size, by have := bytes.toNat_lt_size; omega⟩⟩ ok

/-- The error of `Effects.invalid_opcode` (`Effects.run`). -/
def Effects.invalidOpcodeError : String := "#UD: Invalid opcode"

def Effects.run {Data : Type} (h : UInt64) : Effects Data → Except String (MachineState Data)
  | .done s => .ok s
  | .unimplemented msg => .error msg
  | .gp_unaligned addr w =>
    .error s!"#GP: Memory op at {repr addr} did not have mandatory alignment of {w}"
  | .divide_error => .error "#DE: Divide error"
  | .invalid_opcode => .error invalidOpcodeError
  | .halt => .error "Processor halted"
  | .unaligned_sp sp => .error s!"SP={sp} (is not 16-byte aligned)"
  | .alignment_fault addr bytes =>
    .error s!"Data Abort: Alignment fault on a {bytes}-byte access at {repr addr}"
  | .data_abort addr bytes => .error s!"Data Abort on a {bytes}-byte access at {repr addr}"
  | .breakpoint imm => .error s!"Breakpoint instruction (immediate {imm.toNat})"
  | .pac_fail => .error "Pointer authentication failure"
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    (ok ()).run h
  | .nonmem_load _ addr _ _ => .error s!"Load at unmapped address {repr addr}"
  | .nonmem_store _ addr _ _ => .error s!"Store at unmapped address {repr addr}"
  | @Effects.undefined _ _ t cont => (cont (t.from_hash h)).run h
  | .exclusive_pass cont => (cont true).run h

/-- The error of an `exclusive_pass` reached with no outcome left (`Effects.runWith`). -/
def Effects.noOutcomeLeft : String := "No outcome left for a store-exclusive"

/-- `run`, with each `exclusive_pass` taking the head of `outs` instead of `h`: the final state and the
outcomes left. An `exclusive_pass` reached with `outs` empty is an error, `noOutcomeLeft`. -/
def Effects.runWith {Data : Type} (h : UInt64) (outs : List Bool) :
    Effects Data → Except String (MachineState Data × List Bool)
  | .exclusive_pass cont => match outs with
    | b :: outs => (cont b).runWith h outs
    | [] => .error noOutcomeLeft
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    (ok ()).runWith h outs
  | @Effects.undefined _ _ t cont => (cont (t.from_hash h)).runWith h outs
  | e => (e.run h).map (·, outs)

/-- Whether some run of `e` reaches an `exclusive_pass`, with each choice of an `enumerated` type resolved both
ways and the other choices by `h`. -/
def Effects.reachesExclusivePass {Data : Type} (h : UInt64) : Effects Data → Bool
  | .exclusive_pass _ => true
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    (ok ()).reachesExclusivePass h
  | @Effects.undefined _ _ t cont =>
    if t.enumerated then (cont (t.from_hash 0)).reachesExclusivePass h || (cont (t.from_hash (-1))).reachesExclusivePass h
    else (cont (t.from_hash h)).reachesExclusivePass h
  | _ => false

def Effects.deterministic {Data : Type} : Effects Data → Bool
  | @Effects.undefined _ _ _ _ => false
  | .exclusive_pass _ => false
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    (ok ()).deterministic
  | _ => true

end Kraken
