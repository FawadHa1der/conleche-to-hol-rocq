(** Preservation of the function-entry ABI contract after the real RSI
    tier-cache setup. Tier selection excludes the sixth argument register. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64RegFrame
  AguaL AguaLCompileContext AguaLLocalTarget AguaLAllocationFacts AguaLFunctionAllocationFacts AguaLFunctionTierFacts
  AguaLAllocatedParameters AguaLParameterEntry AguaLZeroEntry AguaLFunctionLocals AguaLTierEntry.
Import ListNotations X64Words X64 X64Frames X64RegFrame AguaLCompileContext AguaLLocalTarget AguaLAllocationFacts
  AguaLFunctionAllocationFacts AguaLFunctionTierFacts AguaLAllocatedParameters AguaLParameterEntry AguaLZeroEntry AguaLFunctionLocals AguaLTierEntry.
Set Implicit Arguments.
Module AguaLTierEntryState.
Lemma argument_before_rsi j r : nth_error argRegs j=Some r -> j<5 -> r<>RSI.
Proof. destruct j as [|[|[|[|[|j]]]]]; cbn [argRegs nth_error]; intros E Bound; try (inversion E; discriminate); lia. Qed.
Theorem parameter_pre_tier c fd l d t vs x : ParameterEntryPre c fd l d vs -> tierVariable c=Some x ->
  RegFrame (oneReg RSI) d t -> ParameterEntryPre c fd l t vs.
Proof.
  intros P Tier F; assert (Selected: AguaLFunctionAllocation.AguaLFunctionAllocation.tierOf fd=Some x) by (rewrite <-(pe_tier P); exact Tier).
  destruct (@tier_parameter fd x Selected) as [X [Small Size]].
  assert (Register: (AguaL.nparams fd<=?length argRegs)=true) by (apply Nat.leb_le; lia).
  constructor.
  - exact (pe_count P).
  - exact (pe_nlocals P).
  - exact (pe_params P).
  - exact (pe_allocation P).
  - exact (pe_tier P).
  - eapply locals_tier_frame; [apply function_allocation_good with (fd:=fd); [exact (pe_allocation P)|exact (pe_tier P)]|
      rewrite Tier; discriminate|exact (pe_locals P)|exact F].
  - exact (pe_fit P).
  - rewrite Register; intros j r R; pose proof (pe_input P) as Input; rewrite Register in Input.
    rewrite (rf_regs F r); [apply Input; exact R|].
    destruct (@firstn_lookup reg argRegs (AguaL.nparams fd) j r R) as [J E].
    unfold oneReg; apply (argument_before_rsi E); cbn [argRegs length] in Small; lia.
  - intro Many; lia.
Qed.
Lemma entry_registers_tier_free c fd : AllocationGood c -> tierVariable c<>None -> ~entryRegisters c fd RSI.
Proof.
  intros Good Tier [R|[x [X R]]]; [unfold oneReg in R; discriminate|].
  unfold localRegisters in R; destruct (lookupAlloc x (allocation c)) as [r|] eqn:E; [|contradiction].
  unfold oneReg in R; subst r; exact (proj2 (proj2 (proj2 (@allocation_reserved c Good x RSI E))) Tier eq_refl).
Qed.
End AguaLTierEntryState.
