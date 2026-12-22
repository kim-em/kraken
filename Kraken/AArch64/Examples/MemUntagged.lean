module

public import Kraken.AArch64.MemDomain
import Kraken.AArch64.Parser
import all Kraken.Mem
import Kraken.Tactics

open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.Parser

public section

namespace Examples.AArch64.MemUntagged

def strbUnknown : Program := ⸨prog|
  strb w1, [x0]⸩

theorem strbUnknown_correct [PACFunction] [SymbolResolver] [WellFormedLayout strbUnknown] :
    FragmentSpec strbUnknown
      (fun s => s.regs.X0 = 0x1000 ∧ s.dmem = ∅ ∧ s.unknownMem = (∅ : DataMem).insert 0x1000 0x5a)
      fun s s' => (s'.dmem.get? 0x1000 = some s.regs.X1.toUInt8 ∧ 0x1000 ∉ s'.unknownMem) ∧
        s'.MemUntagged := by
  intro s ⟨hx0, hd, hu⟩
  refine eventually_weaken _ (fun st => (st.pc = strbUnknown.toExecutable.addrOf strbUnknown.length ∧
      st.data.dmem.get? 0x1000 = some s.regs.X1.toUInt8 ∧ 0x1000 ∉ st.data.unknownMem) ∧
        st.data.MemUntagged) _ _ (fun _ h => ⟨h.1.1, h.1.2, h.2⟩) (Eventually.memUntagged ?_ ?_)
  · kprologue strbUnknown with s
    sym => kstep; tactic =>
    simp only at hx0 hd hu
    subst hx0 hd hu
    have haddr : BitVec.extractLsb' 0 64 (4096 : UInt64).toBitVec + BitVec.ofInt 64 (Int64.toInt 0) =
        4096#64 := by decide
    simp (config := { zetaDelta := true }) only [haddr, MachineData.store, Mem.loadInt, Mem.loadBytes,
      MachineData.mapped, MachineData.write, Mem.storeBytes, List.At, Kraken.Effects.All_require_write_access,
      MemWidth.bytes, List.range_one, List.map_cons, List.map_nil, BitVec.ofNat_eq_ofNat,
      Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty, List.mapM_cons, List.mapM_nil]
    simp [Kraken.Effects.All]
    refine .done _ ⟨rfl, ?_, ?_⟩
    · simp only [Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_empty, Option.or_none]
      have hb : ((X1.toNat : Int).bmod 256 % 2 ^ 8).toNat.toUInt8 = X1.toUInt8 := by
        rw [show (2 : Int) ^ 8 = (256 : Nat) from rfl, Int.bmod_emod]
        apply UInt8.toNat_inj.mp
        simp
        omega
      simp [Int.toBytes, hb]
    · simp [Int.toBytes]
  · rintro a ha
    simp [hd, hu] at ha
    subst ha
    decide

end Examples.AArch64.MemUntagged
