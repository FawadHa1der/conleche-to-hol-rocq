(** Exact initialization footprint excludes register-allocated local slots.
    This is needed for true frameless leaves without phantom stack writes. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaL AguaLCompileContext AguaLLocalTarget AguaLLocalState AguaLFunctionAllocation AguaLFunctionAllocationFacts AguaLFunctionTierFacts
  AguaLFunctionEntry AguaLZeroEntry AguaLRegisterParameters AguaLAllocatedParameters AguaLCopyResultsContract
  AguaLCopyParameterStep AguaLCopyParametersContract AguaLCopyParameters AguaLParameterEntry.
Import ListNotations X64Words X64 X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame AguaLCompileContext
  AguaLLocalTarget AguaLLocalState AguaLFunctionAllocation AguaLFunctionAllocationFacts AguaLFunctionTierFacts AguaLFunctionEntry AguaLZeroEntry
  AguaLRegisterParameters AguaLAllocatedParameters AguaLCopyResultsContract AguaLCopyParameterStep AguaLCopyParametersContract AguaLCopyParameters AguaLParameterEntry.
Set Implicit Arguments.
Module AguaLTightParameterEntry.
Record TightParameterEntryResult c fd l d vs t : Prop := {
  tpe_frame : FullFrame (oneReg RAX) (localSetMem c d (seq 0 (AguaL.nparams fd))) d t;
  tpe_locals : LocalsAt c (incomingSource fd l vs) t
}.
Theorem parameter_entry_tight c fd l d vs : ParameterEntryPre c fd l d vs ->
  Triple (parameterEntry c fd) (fun t=>t=d) (fun t=>TightParameterEntryResult c fd l d vs t).
Proof.
  intro P; unfold parameterEntry; pose proof (pe_input P) as Input.
  destruct (AguaL.nparams fd<=?length argRegs)%nat eqn:Register.
  - apply Nat.leb_le in Register; assert (Len: length (firstn (AguaL.nparams fd) argRegs)=AguaL.nparams fd).
    { rewrite length_firstn; apply Nat.min_l; exact Register. }
    assert (Values: map (regs d) (firstn (AguaL.nparams fd) argRegs)=vs).
    { apply incoming_register_list; [rewrite Len; symmetry; exact (pe_count P)|exact Input]. }
    eapply triple_weaken; [intros t E; exact E| |apply storeParams_correct].
    + intros t Q; constructor.
      * eapply full_weaken; [| |exact (params_frame Q)].
        -- intros r No; contradiction.
        -- intros q [x [X M]]; exists x; split; [rewrite Len in X; exact X|].
           exact M.
      * pose proof (params_locals Q) as L; unfold parameterSource in L; rewrite Len,Values in L; exact L.
    + apply function_allocation_good with (fd:=fd); [exact (pe_allocation P)|exact (pe_tier P)].
    + exact (pe_locals P).
    + rewrite Len; cbn; rewrite (pe_nlocals P); exact (pe_params P).
    + exact (pe_fit P).
    + apply function_parameter_allocation; exact (pe_allocation P).
  - apply Nat.leb_gt in Register.
    assert (Empty:allocation c=[]).
    { rewrite (pe_allocation P); apply stack_params_allocation; exact Register. }
    replace (AguaL.nparams fd) with (length vs) at 1 by exact (pe_count P).
    eapply triple_weaken; [intros t E; exact E| |apply (@copyParams_correct vs c l d 0); constructor].
    + intros t Q; constructor.
      * eapply full_weaken; [intros r R; exact R| |exact (cp_frame Q)].
        intros q [x [X Region]]; exists x; split; [rewrite (pe_count P) in X; exact X|].
        unfold localRegion; rewrite Empty; exact Region.
      *
      unfold incomingSource; rewrite <-(pe_count P); exact (cp_final_locals Q).
    + rewrite (pe_allocation P); apply stack_params_allocation; exact Register.
    + exact (pe_locals P).
    + change (length vs<=localsCount c)%nat. rewrite (pe_count P),(pe_nlocals P); exact (pe_params P).
    + exact (pe_fit P).
    + exact Input.
    + exact (pe_separate P Register).
Qed.
Print Assumptions parameter_entry_tight.
End AguaLTightParameterEntry.
