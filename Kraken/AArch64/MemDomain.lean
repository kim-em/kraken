module

public import Kraken.AArch64.OmniSemantics
import all Kraken.Mem
public meta import Lean.Elab.Tactic

/-!
# The memory domain of an AArch64 run

No AArch64 step maps an address: every byte in memory after a step, known (`dmem`) or UNKNOWN
(`unknownMem`), was in memory before it. A store writes bytes that are in memory, and the UNKNOWN
transitions (`MachineData.unknownAt`, `MachineData.write`) move bytes between the two maps. The device
effects (`nonmem_load`, `nonmem_store`), whose callbacks return any memory, are rejected by
`Effects.All`. So a property of every mapped address, such as `MachineData.MemUntagged`, holds
throughout a run once it holds initially (`Eventually.within`). This concerns the data memory only, not
branch targets.
-/

@[expose] public section

namespace Kraken.AArch64

open Kraken (require_access)
open Std

/-- Every address in memory, known (`dmem`) or UNKNOWN (`unknownMem`), satisfies `D`. -/
def MachineData.Within (s : MachineData) (D : BitVec 64 → Prop) : Prop :=
  ∀ a, a ∈ s.dmem ∨ a ∈ s.unknownMem → D a

/-- Every address in memory, known or UNKNOWN, is untagged: below `2^56`, its top byte zero (`tagged`).
Kraken does not model top-byte-ignore, so this rules out a tagged alias of a mapped byte for the data
accesses it models. It does not constrain branch targets: a branch to a tagged address keeps its top
byte in the PC. -/
def MachineData.MemUntagged (s : MachineData) : Prop :=
  s.Within fun a => a.toNat < 2 ^ 56

/-- Every state `e` finishes in satisfies `post`, whichever choices are made. Unlike `All`, an effect that
finishes in no state satisfies it, and so does a device access, whose callback `All` does not follow. -/
private def Effects.Leaves (post : MachineState → Prop) : Effects → Prop
  | .done a => post a
  | .unimplemented _ => True
  | .gp_unaligned .. => True
  | .divide_error => True
  | .invalid_opcode => True
  | .halt => True
  | .unaligned_sp .. => True
  | .alignment_fault .. => True
  | .data_abort .. => True
  | .breakpoint .. => True
  | .pac_fail => True
  | .nonmem_load .. => True
  | .nonmem_store .. => True
  | @Kraken.Effects.undefined _ α _ cont => ∀ v : α, Effects.Leaves post (cont v)
  | .exclusive_pass cont => ∀ b : Bool, Effects.Leaves post (cont b)
  | .require_read_access _ cont => Effects.Leaves post (cont ())
  | .require_write_access _ cont => Effects.Leaves post (cont ())
  | .require_exec_access _ cont => Effects.Leaves post (cont ())

private theorem Effects.All_and_Leaves {P Q : MachineState → Prop} (e : Effects) (h : e.All P)
    (hl : Effects.Leaves Q e) : e.All fun s => P s ∧ Q s := by
  induction e <;> simp_all [Kraken.Effects.All, Effects.Leaves]

variable {D : BitVec 64 → Prop} {Q : MachineState → Prop}

private theorem MachineData.mem_of_mapped {s : MachineData} {addr : BitVec 64} {n : Nat}
    (hm : s.mapped addr n = true) {i : Nat} (hi : i < n) :
    addr + .ofNat 64 i ∈ s.dmem ∨ addr + .ofNat 64 i ∈ s.unknownMem := by
  simp only [MachineData.mapped, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    ExtHashMap.contains_iff_mem] at hm
  exact hm i hi

private theorem MachineData.write_within {s : MachineData} {addr : BitVec 64} {bs : List UInt8}
    (hs : s.Within D) (hm : s.mapped addr bs.length = true) : (s.write addr bs).Within D := by
  have herase : ∀ (l : List Nat) (m : DataMem) a,
      a ∈ l.foldl (fun m i => m.erase (addr + .ofNat 64 i)) m → a ∈ m := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons i l ih => exact fun m a h => (ExtHashMap.mem_erase.mp (ih _ a h)).2
  rintro a (ha | ha)
  · simp only [MachineData.write, Mem.storeBytes] at ha
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff, mem_At_iff] at ha
    rcases ha with ha | ⟨i, hi, rfl⟩
    · exact hs a (.inl ha)
    · exact hs _ (MachineData.mem_of_mapped hm hi)
  · exact hs a (.inr (herase _ _ a ha))

private theorem Mem.mem_of_loadInt {m : DataMem} {addr : BitVec 64} {n : Nat} {v : Int}
    (h : Mem.loadInt m addr n = some v) {i : Nat} (hi : i < n) : addr + .ofNat 64 i ∈ m := by
  have hsome : ∀ (l : List (Option UInt8)) bs, l.mapM id = some bs → ∀ x ∈ l, x.isSome := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => cases x <;> simp_all [List.mapM_cons, Option.bind_eq_some_iff]
  simp only [Mem.loadInt, Mem.loadBytes, Option.map_eq_some_iff] at h
  obtain ⟨bs, hbs, -⟩ := h
  have := hsome _ bs hbs _ (List.mem_map_of_mem (f := fun i => m.get? (addr + .ofNat 64 i))
    (List.mem_range.mpr hi))
  simpa [ExtHashMap.isSome_getElem?_iff_mem] using this

private theorem MachineData.storeInt_within {s : MachineData} {addr : BitVec 64} {n : Nat} {v v' : Int}
    (hs : s.Within D) (h : Mem.loadInt s.dmem addr n = some v') :
    ({ s with dmem := Mem.storeInt s.dmem addr n v } : MachineData).Within D := by
  rintro a (ha | ha)
  · simp only [Mem.storeInt, Mem.storeBytes] at ha
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff, mem_At_iff, Int.toBytes_length] at ha
    rcases ha with ha | ⟨i, hi, rfl⟩
    · exact hs _ (.inl ha)
    · exact hs _ (.inl (Mem.mem_of_loadInt h hi))
  · exact hs _ (.inr ha)

open Lean Meta Elab Tactic in
/-- Closes a goal `Effects.Leaves Q (k ..)` with a continuation hypothesis
`∀ .., s'.Within D → Effects.Leaves Q (k ..)`, selected by its type, and its premise by `assumption`. -/
local elab "leaves_cont" : tactic => liftMetaTactic fun g => do
  for h in ← getLCtx do
    unless h.isImplementationDetail do
      if ← forallTelescopeReducing h.type fun _ b => pure (b.isAppOf ``Effects.Leaves) then
        let saved ← saveState
        try
          let gs ← withReducible (g.apply h.toExpr)
          gs.forM (·.assumption)
          return []
        catch _ => saved.restore
  throwError "leaves_cont: no continuation hypothesis applies"

/-- One step of proving `Effects.Leaves Q e`: a continuation (`leaves_cont`), a definition unfolded, an
introduction, or a case split. -/
local macro "leaves_step" : tactic => `(tactic| first
  | leaves_cont
  | simp only [Effects.Leaves, MachineData.setRegOrZr, MachineData.setRegOrSp, MachineData.reserve,
      require_access, MachineData.deviceView, checkAlignment, AddrExpr.checkSPAlignment,
      UnscaledAddrExpr.checkSPAlignment, BaseAddrExpr.checkSPAlignment, BaseAddrExpr.interpAtomic,
      BaseAddrExpr.interpStoreExclusive, writeFailedCAS, MachineData.overlap, exclusiveTagged,
      exclusiveOutsideMemory, implies_true, forall_const]
  | with_reducible intro _
  | split)

private theorem AddrExpr.eval_within [Labels] [SymbolResolver] {mem : AddrExpr} {s : MachineData}
    {p : Std.Rco Int64} (hs : s.Within D) : (mem.eval s p).2.Within D := by
  unfold AddrExpr.eval
  repeat' split
  all_goals exact hs

private theorem MachineData.readBytes_leaves {s : MachineData} {addr : BitVec 64} {n : Nat}
    {k : List UInt8 → Effects} (hk : ∀ bs, Effects.Leaves Q (k bs)) :
    Effects.Leaves Q (s.readBytes addr n k) := by
  induction n generalizing addr k with
  | zero => exact hk []
  | succ n ih =>
    simp only [MachineData.readBytes]
    split
    · exact ih fun _ => hk _
    · simp only [Effects.Leaves]
      exact fun _ => ih fun _ => hk _

private theorem MachineData.load_leaves {s : MachineData} {addr : BitVec 64} {w : MemWidth}
    {ret : w.type → MachineData → Effects} (hs : s.Within D)
    (hk : ∀ v s', s'.Within D → Effects.Leaves Q (ret v s')) : Effects.Leaves Q (s.load addr w ret) := by
  unfold MachineData.load
  repeat' leaves_step
  all_goals exact MachineData.readBytes_leaves fun _ => hk _ _ hs

private theorem MachineData.store_leaves {s : MachineData} {addr : BitVec 64} {w : MemWidth} {v : w.type}
    {ret : MachineData → Effects} (hs : s.Within D)
    (hk : ∀ s', s'.Within D → Effects.Leaves Q (ret s')) : Effects.Leaves Q (s.store addr v ret) := by
  unfold MachineData.store
  repeat' leaves_step
  all_goals refine hk _ ?_
  · exact MachineData.storeInt_within hs ‹_›
  · exact MachineData.write_within hs (by rwa [Int.toBytes_length])
  · exact MachineData.storeInt_within hs ‹_›
  · exact MachineData.write_within hs (by rwa [Int.toBytes_length])

private theorem MachineData.unknownAt_leaves {s : MachineData} {addr : BitVec 64} {n : Nat}
    {k : MachineData → Effects} (hs : s.Within D)
    (hk : ∀ s', s'.Within D → Effects.Leaves Q (k s')) : Effects.Leaves Q (s.unknownAt addr n k) := by
  induction n generalizing s addr with
  | zero => exact hk s hs
  | succ n ih =>
    simp only [MachineData.unknownAt]
    split
    · simp only [Effects.Leaves]
      refine fun b => ih ?_
      have hm := MachineData.mem_of_mapped ‹_› Nat.zero_lt_one
      rw [BitVec.add_zero] at hm
      rintro a (ha | ha)
      · exact hs a (.inl (ExtHashMap.mem_erase.mp ha).2)
      · rcases ExtHashMap.mem_insert.mp ha with ha | ha
        · rw [← beq_iff_eq.mp ha]; exact hs _ hm
        · exact hs a (.inr ha)
    · exact ih hs

/-- `leaves_step`, or a load, a store, or UNKNOWN bytes, by their lemmas above. -/
local macro "leaves_mem" : tactic => `(tactic| first
  | ((with_reducible apply MachineData.load_leaves) <;>
      first | assumption | exact AddrExpr.eval_within ‹_› | intros)
  | ((with_reducible apply MachineData.store_leaves) <;>
      first | assumption | exact AddrExpr.eval_within ‹_› | intros)
  | ((with_reducible apply MachineData.unknownAt_leaves) <;> first | assumption | intros)
  | leaves_step)

private theorem MachineData.storeExclusiveAt_leaves {s : MachineData} {addr : BitVec 64}
    {status : RegOrZr .W32} {bytes : Nat} {pair tagChecked : Bool} {n : Nat} {v : Option (BitVec n)}
    {next : MachineData → Effects} (hs : s.Within D)
    (hk : ∀ s', s'.Within D → Effects.Leaves Q (next s')) :
    Effects.Leaves Q (s.storeExclusiveAt addr status bytes pair tagChecked v next) := by
  unfold MachineData.storeExclusiveAt
  repeat' leaves_mem
  all_goals
    refine hk _ (MachineData.write_within (s := { s with excl := .openAccess }) hs ?_)
    rw [Int.toBytes_length]
    simpa using ‹¬(!_) = true›

/-- `leaves_mem`, or a store-exclusive by its lemma above. -/
local macro "leaves_excl" : tactic => `(tactic| first
  | ((with_reducible apply MachineData.storeExclusiveAt_leaves) <;> first | assumption | intros)
  | leaves_mem)

private theorem BaseAddrExpr.interpLoadExclusive_leaves {mem : BaseAddrExpr} {s : MachineData} {bytes : Nat}
    {pair : Bool} {load : BitVec 64 → MachineData → Effects} (hs : s.Within D)
    (hk : ∀ a s', s'.Within D → Effects.Leaves Q (load a s')) :
    Effects.Leaves Q (mem.interpLoadExclusive s bytes pair load) := by
  unfold BaseAddrExpr.interpLoadExclusive
  repeat' leaves_step

private theorem BaseAddrExpr.interpStoreExclusiveOverlaps_leaves {mem : BaseAddrExpr} {s : MachineData}
    {status : RegOrZr .W32} {dataOverlap : Bool} {bytes : Nat} {pair : Bool} {n : Nat} {v : BitVec n}
    {next : MachineData → Effects} (hs : s.Within D)
    (hk : ∀ s', s'.Within D → Effects.Leaves Q (next s')) :
    Effects.Leaves Q (mem.interpStoreExclusiveOverlaps s status dataOverlap bytes pair v next) := by
  unfold BaseAddrExpr.interpStoreExclusiveOverlaps
  repeat' leaves_excl

private theorem BaseAddrExpr.interpAtomicOp_leaves {w : MemWidth} {mem : BaseAddrExpr} {s : MachineData}
    {op : AtomicOp} {v : w.type} {ret : w.type → MachineData → Effects} (hs : s.Within D)
    (hk : ∀ v s', s'.Within D → Effects.Leaves Q (ret v s')) :
    Effects.Leaves Q (mem.interpAtomicOp s op v ret) := by
  unfold BaseAddrExpr.interpAtomicOp
  repeat' leaves_mem

private theorem BaseAddrExpr.interpCAS_leaves {w : MemWidth} {mem : BaseAddrExpr} {s : MachineData}
    {cmp new : w.type} {ret : w.type → MachineData → Effects} (hs : s.Within D)
    (hk : ∀ v s', s'.Within D → Effects.Leaves Q (ret v s')) :
    Effects.Leaves Q (mem.interpCAS s cmp new ret) := by
  unfold BaseAddrExpr.interpCAS
  repeat' leaves_mem

private theorem BaseAddrExpr.interpCASP_leaves {w : RegWidth} {mem : BaseAddrExpr} {s : MachineData}
    {cmp1 cmp2 new1 new2 : w.type} {ret : w.type → w.type → MachineData → Effects} (hs : s.Within D)
    (hk : ∀ v1 v2 s', s'.Within D → Effects.Leaves Q (ret v1 v2 s')) :
    Effects.Leaves Q (mem.interpCASP s cmp1 cmp2 new1 new2 ret) := by
  unfold BaseAddrExpr.interpCASP
  repeat' leaves_mem

/-- `leaves_excl`, or an access of an instruction by its lemma above. -/
local macro "leaves" : tactic => `(tactic| first
  | ((with_reducible apply BaseAddrExpr.interpLoadExclusive_leaves) <;> first | assumption | intros)
  | ((with_reducible apply BaseAddrExpr.interpStoreExclusiveOverlaps_leaves) <;>
      first | assumption | intros)
  | ((with_reducible apply BaseAddrExpr.interpAtomicOp_leaves) <;> first | assumption | intros)
  | ((with_reducible apply BaseAddrExpr.interpCAS_leaves) <;> first | assumption | intros)
  | ((with_reducible apply BaseAddrExpr.interpCASP_leaves) <;> first | assumption | intros)
  | simp only [AddrExpr.interpLoad, AddrExpr.interpStore, UnscaledAddrExpr.interpLoad,
      UnscaledAddrExpr.interpStore, BaseAddrExpr.interpLoad, BaseAddrExpr.interpStore,
      Literal.interpLoad, AddrOrLit.interpLoad]
  | leaves_excl)

private theorem Operation.interp_leaves [PACFunction] [Labels] [SymbolResolver] {w : RegWidth} (i : Operation w)
    (p : Std.Rco Int64) {s : MachineData} {next : MachineData → Effects}
    {jmp : Int64 → MachineData → Effects} (hs : s.Within D)
    (hnext : ∀ s', s'.Within D → Effects.Leaves Q (next s'))
    (hjmp : ∀ a s', s'.Within D → Effects.Leaves Q (jmp a s')) :
    Effects.Leaves Q (i.interp p s next jmp) := by
  cases i <;> unfold Operation.interp <;> repeat' leaves

private theorem Directives.interp_leaves [PACFunction] [Labels] [SymbolResolver] (ds : List (Kraken.Sized Directive))
    {s : MachineData} {pc : Int64} {ret : Int64 → MachineData → Effects} (hs : s.Within D)
    (hjmp : ∀ a s', s'.Within D → Effects.Leaves Q (ret a s')) :
    Effects.Leaves Q (Directives.interp ds s pc ret) := by
  induction ds generalizing s pc with
  | nil => exact hjmp _ _ hs
  | cons c ds ih =>
    simp only [Directives.interp, Directive.interp, Instr.interp]
    split
    · exact ih hs
    · exact Operation.interp_leaves _ _ hs (fun _ => ih) hjmp
    all_goals repeat' first | exact ih hs | split | simp only [Effects.Leaves]

/-- A step maps no address: when every address in memory, known or UNKNOWN, satisfies `D`, so does every
address in memory in each state the step reaches. -/
theorem step1_within [PACFunction] [SymbolResolver] {e : Executable} {s : MachineState} {post : MachineState → Prop}
    {D : BitVec 64 → Prop} (h : step1 e s post) (hs : s.data.Within D) :
    step1 e s fun s' => post s' ∧ s'.data.Within D := by
  refine Effects.All_and_Leaves _ h ?_
  letI := e.labels
  exact Directives.interp_leaves _ hs fun _ _ h => h

/-- A run maps no address: when memory is within `D` initially, it is within `D` in each state the run
ends in, and, by `step1_within`, in each state it passes through. -/
theorem Eventually.within [PACFunction] [SymbolResolver] {e : Executable} {post : MachineState → Prop} {s : MachineState}
    {D : BitVec 64 → Prop} (h : Eventually (step1 e) post s) (hs : s.data.Within D) :
    Eventually (step1 e) (fun s' => post s' ∧ s'.data.Within D) s := by
  induction h with
  | done s hp => exact .done s ⟨hp, hs⟩
  | step s mid hstep _ ih => exact .step s _ (step1_within hstep hs) fun m hm => ih m hm.1 hm.2

/-- A run from a state whose memory is untagged (`MachineData.MemUntagged`) ends in states whose memory is
untagged, and passes only through such states (`Eventually.within`): an assumption that data memory is
untagged throughout a run is one on its initial state. -/
theorem Eventually.memUntagged [PACFunction] [SymbolResolver] {e : Executable} {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 e) post s) (hs : s.data.MemUntagged) :
    Eventually (step1 e) (fun s' => post s' ∧ s'.data.MemUntagged) s :=
  Eventually.within h hs

end Kraken.AArch64
