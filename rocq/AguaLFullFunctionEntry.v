(** Complete concrete function initialization: optional tier cache,
    register/stack arguments, and selective zeroing, all in actual emitted
    order. The final locals and cache satisfy the source entry invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaL AguaLGenContract AguaLCompileContext AguaLTier AguaLLocalState AguaLDefAssignEntry
  AguaLFunctionAllocationFacts AguaLFunctionTierFacts AguaLFunctionEntry AguaLCopyResultsContract
  AguaLParameterEntry AguaLFunctionLocals AguaLTierEntry AguaLTierEntryState.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame AguaLGenContract AguaLCompileContext
  AguaLTier AguaLLocalState AguaLDefAssignEntry AguaLFunctionAllocationFacts AguaLFunctionTierFacts AguaLFunctionEntry
  AguaLCopyResultsContract AguaLParameterEntry AguaLFunctionLocals AguaLTierEntry AguaLTierEntryState.
Set Implicit Arguments.
Module AguaLFullFunctionEntry.
Definition functionInitialization c fd := tierEntry c++(parameterEntry c fd++localEntry c fd).
Definition initializationRegisters c fd := regUnion (oneReg RSI) (entryRegisters c fd).
Record FunctionEntryResult c fd l d vs t : Prop := {
  fe_frame : FullFrame (initializationRegisters c fd) (entryMemory fd d) d t;
  fe_locals : LocalsAt c (entrySource fd l vs) t;
  fe_initialized : Initialized (AguaL.nparams fd) (AguaL.nlocals fd) (AguaL.body fd)
    vs (AguaL.heap l) (entrySource fd l vs);
  fe_cached : CachedTier (exprContext c) (entrySource fd l vs) t
}.
Lemma firstn_at A n (xs:list A) j : (j<n)%nat -> nth_error (firstn n xs) j=nth_error xs j.
Proof.
  revert xs j; induction n as [|n IH]; intros xs j Bound; [lia|].
  destruct xs as [|x xs]; [destruct j; reflexivity|]. destruct j as [|j]; [reflexivity|].
  cbn [firstn nth_error]; apply IH; lia.
Qed.
Lemma tier_argument_input c fd l d vs x : ParameterEntryPre c fd l d vs -> tierVariable c=Some x ->
  (x<AguaL.nparams fd)%nat /\ regs d (nth x argRegs RDI)=AguaL.localsInit vs x.
Proof.
  intros P Tier; assert (Selected: AguaLFunctionAllocation.AguaLFunctionAllocation.tierOf fd=Some x) by (rewrite <-(pe_tier P); exact Tier).
  destruct (@tier_parameter fd x Selected) as [X [Small Size]]; split; [exact X|].
  pose proof (pe_input P) as Input.
  assert (Register: (AguaL.nparams fd<=?length argRegs)%nat=true) by (apply Nat.leb_le; lia).
  rewrite Register in Input; apply Input; rewrite firstn_at; [apply nth_error_nth'; lia|exact X].
Qed.
Theorem functionInitialization_correct c fd l d vs : ParameterEntryPre c fd l d vs ->
  Triple (functionInitialization c fd) (fun t=>t=d) (fun t=>FunctionEntryResult c fd l d vs t).
Proof.
  intro P; unfold functionInitialization; destruct (tierVariable c) as [x|] eqn:Tier.
  - eapply triple_bind; [apply tierEntry_value; exact Tier|].
    intros mid Cache; eapply triple_weaken; [intros t E; exact E| |apply functionLocals_correct; eapply parameter_pre_tier;
      [exact P|exact Tier|exact (rv_frame Cache)]].
    intros t Rest; constructor.
    + eapply full_weaken; [| |eapply full_trans; [apply full_from_register with (B:=fun _=>False); exact (rv_frame Cache)|exact (fl_frame Rest)]].
      * intros r R; exact R.
      * intros q [No|[y [Y M]]]; [contradiction|]. exists y; split; [exact Y|].
        rewrite (@localSlot_frame d mid (oneReg RSI) (fun _=>False) y (@full_from_register (oneReg RSI) (fun _=>False) d mid (rv_frame Cache)) ltac:(unfold oneReg; discriminate)) in M.
        exact M.
    + exact (fl_locals Rest).
    + exact (fl_initialized Rest).
    + intros y Y; change (tierVariable c=Some y) in Y; rewrite Tier in Y; inversion Y; subst y.
      rewrite (full_regs (fl_frame Rest) RSI), (rv_value Cache).
      * destruct (@tier_argument_input c fd l d vs x P Tier) as [X Arg].
        destruct (fl_initialized Rest) as [Heap [Params Zeros]]; rewrite Arg,(Params x X); reflexivity.
      * apply entry_registers_tier_free; [apply function_allocation_good with (fd:=fd); [exact (pe_allocation P)|exact (pe_tier P)]|
          rewrite Tier; discriminate].
  - unfold tierEntry; rewrite Tier; cbn [app]; eapply triple_weaken; [intros t E; exact E| |apply functionLocals_correct; exact P].
    intros t Rest; constructor.
    + eapply full_weaken; [intros r R; right; exact R|intros q Q; exact Q|exact (fl_frame Rest)].
    + exact (fl_locals Rest).
    + exact (fl_initialized Rest).
    + intros x X; change (tierVariable c=Some x) in X; rewrite Tier in X; discriminate.
Qed.
Print Assumptions functionInitialization_correct.
End AguaLFullFunctionEntry.
