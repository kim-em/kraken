module

/-
Omnisemantics for AArch64.
-/

public import Kraken.AArch64.Monotonicity
public import Kraken.AArch64.Semantics
public import Kraken.OmniSemantics

@[expose] public section

namespace Kraken.AArch64

open Kraken (Layout WellFormedLayout Labels label?_isSome_of_mem
  labels_append_left_subset labels_append_right_subset)

def step1 (e : Executable) (s : MachineState) (post : @Post MachineState) : Prop :=
  (Executable.step e s .done).All post

abbrev FragmentSpec := @Kraken.FragmentSpec _ _ _ step1
abbrev CallSpec := @Kraken.CallSpec _ _ _ step1

/-- `FragmentSpec` for code linked against `R`. -/
abbrev LinkedFragmentSpec (R : SymbolResolver) :=
  @Kraken.FragmentSpec _ _ _ fun e => step1 (Executable.withResolver e R)

theorem step1_withResolver_resolver (e : Executable) :
    step1 (Executable.withResolver e e.resolver) = step1 e := by
  funext s post
  unfold step1 Executable.step
  dsimp only
  rw [Executable.labels_withResolver, Executable.directivesAtAddress_withResolver,
    Executable.resolver_withResolver]

/-- An aligned store-exclusive that matches the monitor exactly, not through a tagged pointer, with its
bytes in memory, reaches `exclusive_pass`: it has the results of the store, with status 0, and of the
failure, with or without an access, with status 1, and opens the monitor in both. -/
@[simp] theorem BaseAddrExpr.interpStoreExclusive_reserved_All (mem : BaseAddrExpr) (s : MachineData)
    (status : RegOrZr .W32) (bytes : Nat) (pair : Bool) {n : Nat} (v : BitVec n) (next : MachineData → Effects)
    (post : MachineState → Prop)
    (hsp : mem.base = .SP → s.regs.SP.toBitVec % 16#64 = 0#64)
    (hexcl : s.excl = .exclusiveAccess ⟨mem.eval s, bytes, pair, mem.tagChecked⟩)
    (halign : mem.eval s % BitVec.ofNat 64 bytes = 0#64) (htag : tagged (mem.eval s) = false)
    (hmem : s.mapped (mem.eval s) bytes) :
    (mem.interpStoreExclusive s status bytes pair v next).All post ↔
      (({ s with excl := .openAccess }.write (mem.eval s) (Int.toBytes bytes v.toInt)).setRegOrZr
          status 0#32 next).All post ∧
        ({ s with excl := .openAccess }.setRegOrZr status 1#32 next).All post := by
  rw [BaseAddrExpr.interpStoreExclusive, BaseAddrExpr.checkSPAlignment_ok mem s _ hsp,
    MachineData.storeExclusiveAt]
  have hmem' : ({ s with excl := .openAccess } : MachineData).mapped (mem.eval s) bytes := hmem
  simp only [hexcl, halign, htag, hmem', Bool.not_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    Kraken.Effects.All_require_write_access, Kraken.Effects.All, Access.forall, Bool.forall_bool,
    and_self, and_comm]

theorem Directives.interp_directivesAtAddress_of_zeroSizePrefix {_ : Labels} [SymbolResolver]
    {p : Program} [l : Layout p] {pc : Int64} {rest : List (Kraken.Sized Directive)}
    (h : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress pc) rest)
    (s : MachineData) (ret : Int64 → MachineData → Effects) :
    Directives.interp (p.toExecutable.directivesAtAddress pc) s pc ret =
      Directives.interp rest s pc ret := by
  obtain ⟨pre, hpre, hz⟩ := h
  rw [hpre]
  have hmem := fun c (hc : c ∈ pre) => Kraken.Program.mem_of_zeroSizePrefix hpre hz hc
  clear hpre hz
  induction pre generalizing s with
  | nil => rfl
  | cons c pre ih =>
    obtain ⟨m, d', hd', rfl, hz0⟩ := hmem c List.mem_cons_self
    simp only [List.cons_append, Directives.interp, Int64.reduceOfNat, Int64.add_zero,
      inert_of_size_zero hd' hz0]
    exact ih s (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))

/- More general version of `step_at` theorem which does not constrain the shape of the postcondition. -/
theorem eventually_of_interp (R : SymbolResolver) {p : Program} [l : WellFormedLayout p]
    {k : Nat} {d : Directive} (hd : p[k]? = some d) {post : @Post MachineState} {s : MachineData}
    (h : letI := p.toExecutable.labels
      (d.interp s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All post) :
    Eventually (step1 (Executable.withResolver p.toExecutable R)) post
      ⟨s, p.toExecutable.addrOf k⟩ := by
  have hc : p.toExecutable.program[k]? = some {directive := d, size := l.size k} := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := p.toExecutable.addrOf_succ hc
  letI : Labels := p.toExecutable.labels
  match hsize : l.size k with
  | 0 =>
    apply Eventually.done
    simpa [hsucc, hsize, inert_of_size_zero hd hsize, Kraken.Effects.All] using h
  | _ + 1 =>
    refine .step _ post ?_ fun _ => .done _
    unfold step1 Executable.step
    dsimp only
    rw [Executable.labels_withResolver, Executable.directivesAtAddress_withResolver,
      Executable.resolver_withResolver]
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
      (Kraken.Program.directivesAtAddress_addrOf p hd (by grind only))]
    simpa [Directives.interp, hsucc, hsize] using h

theorem step_at_withResolver (R : SymbolResolver) {p : Program} [WellFormedLayout p] {k : Nat}
    {d : Directive} (hd : p[k]? = some d) {post : @Post MachineState} {s : MachineData}
    (h : letI := p.toExecutable.labels
      (d.interp s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All
          (Eventually (step1 (Executable.withResolver p.toExecutable R)) post)) :
    Eventually (step1 (Executable.withResolver p.toExecutable R)) post
      ⟨s, p.toExecutable.addrOf k⟩ :=
  eventually_trans _ _ _ _ (eventually_of_interp R hd h) fun _ => id

/- This theorem is meant to be used when the user is doing a proof over `Eventually` and wants to keep the
   state of the goal as an `Eventually` -/
theorem step_at {p : Program} [WellFormedLayout p] {k : Nat} {d : Directive}
    (hd : p[k]? = some d) {post : @Post MachineState} {s : MachineData}
    (h : letI := p.toExecutable.labels
      (d.interp s
        ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All (Eventually (step1 p.toExecutable) post)) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  rw [← step1_withResolver_resolver] at h ⊢
  exact step_at_withResolver _ hd h

theorem Eventually.mono_of_zeroSizePrefix (R : SymbolResolver) {p q : Program}
    [Kraken.Layout p] [Kraken.Layout q]
    (hlabels : p.toExecutable.labels ⊆ q.toExecutable.labels)
    (hbound : p.usedLabels ⊆ Kraken.Program.labels p)
    (hdirs : ∀ pc, Kraken.Program.ContainsAddr p pc →
      Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress pc)
        (p.toExecutable.directivesAtAddress pc))
    {post : MachineState → Prop} {init : MachineState}
    (h : Eventually (step1 (Executable.withResolver p.toExecutable R)) post init) :
    Eventually (step1 (Executable.withResolver q.toExecutable R)) post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    by_cases hpc : Kraken.Program.ContainsAddr p s.pc
    · refine .step s mid_p ?_ ih
      dsimp only [step1, Executable.step] at hstep ⊢
      rw [Executable.labels_withResolver, Executable.directivesAtAddress_withResolver,
        Executable.resolver_withResolver] at hstep ⊢
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix (hdirs s.pc hpc),
        ← Directives.interp_mono hlabels _ fun c hc l hl => ?_]
      · exact hstep
      · obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
        exact label?_isSome_of_mem (hbound (List.mem_flatMap.mpr ⟨p[i], List.getElem_mem _, hl⟩))
    · have hall0 : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress s.pc) [] :=
        ⟨p.toExecutable.directivesAtAddress s.pc, by simp,
          fun c hc => Classical.byContradiction fun hz =>
            hpc (Kraken.Program.containsAddr_of_mem_directivesAtAddress p hc (Nat.pos_of_ne_zero hz))⟩
      dsimp only [step1, Executable.step] at hstep
      rw [Executable.labels_withResolver, Executable.directivesAtAddress_withResolver,
        Executable.resolver_withResolver] at hstep
      letI := p.toExecutable.labels
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix hall0,
          Directives.interp, Kraken.Effects.All] at hstep
      exact ih ⟨s.data, s.pc⟩ hstep

theorem Eventually.append_left_withResolver (R : SymbolResolver) (p₁ p₂ : Program)
    [layout : Kraken.WellFormedLayout (p₁ ++ p₂)]
    (hbound : p₁.usedLabels ⊆ Kraken.Program.labels p₁)
    (post : MachineState → Prop) (init : MachineState)
    (h : letI := layout.take p₁
         Eventually (step1 (Executable.withResolver p₁.toExecutable R)) post init) :
    Eventually (step1 (Executable.withResolver (p₁ ++ p₂).toExecutable R)) post init :=
  letI := layout.take p₁
  Eventually.mono_of_zeroSizePrefix R (labels_append_left_subset p₁ p₂) hbound
    (fun pc hpc => ⟨[], by rw [Kraken.Program.directivesAtAddress_append_left p₁ p₂ pc hpc]; rfl, by simp⟩) h

theorem Eventually.append_right_withResolver (R : SymbolResolver) (p₁ p₂ : Program)
    [layout : Kraken.WellFormedLayout (p₁ ++ p₂)]
    (hbound : p₂.usedLabels ⊆ Kraken.Program.labels p₂)
    (post : MachineState → Prop) (init : MachineState)
    (h : letI := layout.drop p₁
         Eventually (step1 (Executable.withResolver p₂.toExecutable R)) post init) :
    Eventually (step1 (Executable.withResolver (p₁ ++ p₂).toExecutable R)) post init :=
  letI := layout.drop p₁
  Eventually.mono_of_zeroSizePrefix R (labels_append_right_subset p₁ p₂) hbound
    (Kraken.Program.directivesAtAddress_append_right p₁ p₂) h

theorem Eventually.append_left (p₁ p₂ : Program) [layout : Kraken.WellFormedLayout (p₁ ++ p₂)]
    (hbound : p₁.usedLabels ⊆ Kraken.Program.labels p₁)
    (post : MachineState → Prop) (init : MachineState)
    (h : letI := layout.take p₁
         Eventually (step1 p₁.toExecutable) post init) :
    Eventually (step1 (p₁ ++ p₂).toExecutable) post init := by
  rw [← step1_withResolver_resolver] at h ⊢
  exact Eventually.append_left_withResolver _ p₁ p₂ hbound post init h

theorem Eventually.append_right (p₁ p₂ : Program) [layout : Kraken.WellFormedLayout (p₁ ++ p₂)]
    (hbound : p₂.usedLabels ⊆ Kraken.Program.labels p₂)
    (post : MachineState → Prop) (init : MachineState)
    (h : letI := layout.drop p₁
         Eventually (step1 p₂.toExecutable) post init) :
    Eventually (step1 (p₁ ++ p₂).toExecutable) post init := by
  rw [← step1_withResolver_resolver] at h ⊢
  exact Eventually.append_right_withResolver _ p₁ p₂ hbound post init h

end Kraken.AArch64
