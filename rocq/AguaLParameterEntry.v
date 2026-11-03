(** The actual ABI selector joins register- and stack-passed parameter
    initialization. Computed allocation facts discharge the skip case. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaL AguaLCompileContext AguaLLocalTarget AguaLLocalState AguaLFunctionAllocation AguaLFunctionAllocationFacts AguaLFunctionTierFacts
  AguaLFunctionEntry AguaLZeroEntry AguaLRegisterParameters AguaLAllocatedParameters AguaLCopyResultsContract
  AguaLCopyParameterStep AguaLCopyParametersContract AguaLCopyParameters.
Import ListNotations X64Words X64 X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame AguaLCompileContext
  AguaLLocalTarget AguaLLocalState AguaLFunctionAllocation AguaLFunctionAllocationFacts AguaLFunctionTierFacts AguaLFunctionEntry AguaLZeroEntry
  AguaLRegisterParameters AguaLAllocatedParameters AguaLCopyResultsContract AguaLCopyParameterStep AguaLCopyParametersContract AguaLCopyParameters.
Set Implicit Arguments.
Module AguaLParameterEntry.
Definition incomingSource fd l vs := AguaL.setLocs l (seq 0 (AguaL.nparams fd)) vs.
Record ParameterEntryPre c fd l d vs : Prop := {
  pe_count : length vs=AguaL.nparams fd;
  pe_nlocals : localsCount c=AguaL.nlocals fd;
  pe_params : (AguaL.nparams fd<=AguaL.nlocals fd)%nat;
  pe_allocation : allocation c=functionAllocation fd;
  pe_tier : tierVariable c=tierOf fd;
  pe_locals : LocalsAt c l d;
  pe_fit : (8*Z.of_nat (localsCount c)<=wordModulus)%Z;
  pe_input : if (AguaL.nparams fd<=?length argRegs)%nat
    then forall j r,nth_error (firstn (AguaL.nparams fd) argRegs) j=Some r -> regs d r=nth j vs (W 0)
    else forall j v,nth_error vs j=Some v -> load 8 (dmem d) (paramAddr d j)=Some (U v);
  pe_separate : (length argRegs<AguaL.nparams fd)%nat -> forall x,In x (seq 0 (length vs)) ->
    forall j,(j<length vs)%nat -> forall b,(b<8)%nat ->
      ~region (addr d (localSlot x)) 8 (offset (paramAddr d j) b)
}.
Record ParameterEntryResult c fd l d vs t : Prop := {
  pe_frame : FullFrame (oneReg RAX) (copyResultMem d (seq 0 (AguaL.nparams fd))) d t;
  pe_final_locals : LocalsAt c (incomingSource fd l vs) t
}.
Lemma incoming_register_list d rs vs : length rs=length vs ->
  (forall j r,nth_error rs j=Some r -> regs d r=nth j vs (W 0)) -> map (regs d) rs=vs.
Proof.
  intros Len Values; apply nth_ext with (d:=W 0) (d':=W 0); [rewrite length_map; exact Len|].
  intros j J; rewrite length_map in J; destruct (nth_error rs j) as [r|] eqn:E.
  - assert (M: nth_error (map (regs d) rs) j=Some (regs d r)) by (rewrite nth_error_map,E; reflexivity).
    rewrite (@nth_error_nth word (map (regs d) rs) j (regs d r) (W 0) M); apply Values; exact E.
  - apply nth_error_None in E; lia.
Qed.
Theorem parameterEntry_correct c fd l d vs : ParameterEntryPre c fd l d vs ->
  Triple (parameterEntry c fd) (fun t=>t=d) (fun t=>ParameterEntryResult c fd l d vs t).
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
           unfold localRegion in M; destruct (lookupAlloc x (allocation c)); [contradiction|exact M].
      * pose proof (params_locals Q) as L; unfold parameterSource in L; rewrite Len,Values in L; exact L.
    + apply function_allocation_good with (fd:=fd); [exact (pe_allocation P)|exact (pe_tier P)].
    + exact (pe_locals P).
    + rewrite Len; cbn; rewrite (pe_nlocals P); exact (pe_params P).
    + exact (pe_fit P).
    + apply function_parameter_allocation; exact (pe_allocation P).
  - apply Nat.leb_gt in Register.
    replace (AguaL.nparams fd) with (length vs) at 1 by exact (pe_count P).
    eapply triple_weaken; [intros t E; exact E| |apply (@copyParams_correct vs c l d 0); constructor].
    + intros t Q; constructor; [rewrite <-(pe_count P); exact (cp_frame Q)|].
      unfold incomingSource; rewrite <-(pe_count P); exact (cp_final_locals Q).
    + rewrite (pe_allocation P); apply stack_params_allocation; exact Register.
    + exact (pe_locals P).
    + change (length vs<=localsCount c)%nat. rewrite (pe_count P),(pe_nlocals P); exact (pe_params P).
    + exact (pe_fit P).
    + exact Input.
    + exact (pe_separate P Register).
Qed.
Print Assumptions parameterEntry_correct.
End AguaLParameterEntry.
