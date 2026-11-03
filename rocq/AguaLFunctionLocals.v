(** Concrete parameter initialization followed by selective zeroing. The
    final represented source state satisfies the proved definite-assignment
    entry condition; untouched slots retain arbitrary incoming values. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaL AguaLGenContract AguaLCompileContext AguaLLocalTarget AguaLLocalState AguaLFunctionAllocationFacts
  AguaLDefAssign AguaLDefAssignEntry AguaLFunctionEntry AguaLZeroEntry AguaLPartialInitialization AguaLParameterState
  AguaLCopyResultsContract AguaLParameterEntry.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame AguaLGenContract AguaLCompileContext
  AguaLLocalTarget AguaLLocalState AguaLFunctionAllocationFacts AguaLDefAssign AguaLDefAssignEntry AguaLFunctionEntry
  AguaLZeroEntry AguaLPartialInitialization AguaLParameterState AguaLCopyResultsContract AguaLParameterEntry.
Set Implicit Arguments.
Module AguaLFunctionLocals.
Definition entryZeros fd := zeroTargets (needZero (AguaL.nparams fd) (AguaL.body fd))
  (AguaL.nparams fd) (AguaL.nlocals fd-AguaL.nparams fd).
Definition entrySource fd l vs := sourceEntry fd (incomingSource fd l vs).
Definition entryRegisters c fd := regUnion (oneReg RAX) (localSetRegs c (entryZeros fd)).
Definition entryMemory fd d := copyResultMem d (seq 0 (AguaL.nlocals fd)).
Record FunctionLocalsResult c fd l d vs t : Prop := {
  fl_frame : FullFrame (entryRegisters c fd) (entryMemory fd d) d t;
  fl_locals : LocalsAt c (entrySource fd l vs) t;
  fl_initialized : Initialized (AguaL.nparams fd) (AguaL.nlocals fd) (AguaL.body fd)
    vs (AguaL.heap l) (entrySource fd l vs)
}.
Lemma incoming_parameter fd l vs j : length vs=AguaL.nparams fd -> (j<AguaL.nparams fd)%nat ->
  AguaL.locals (incomingSource fd l vs) j=AguaL.localsInit vs j.
Proof.
  intros Count J; unfold incomingSource,AguaL.localsInit; rewrite <-Count.
  change j with (0+j)%nat at 1; apply setLocs_sequence; lia.
Qed.
Theorem functionLocals_correct c fd l d vs : ParameterEntryPre c fd l d vs ->
  Triple (parameterEntry c fd++localEntry c fd) (fun t=>t=d)
    (fun t=>FunctionLocalsResult c fd l d vs t).
Proof.
  intro P; eapply triple_bind; [apply parameterEntry_correct; exact P|].
  intros ds Params; eapply triple_weaken; [intros t E; exact E| |apply localEntry_correct with (vs:=vs) (m:=AguaL.heap l)].
  - intros t [Zeros Init]; constructor.
    + eapply full_weaken; [| |eapply full_trans; [exact (pe_frame Params)|exact (zero_list_frame Zeros)]].
      * intros r R; exact R.
      * intros q [[x [X M]]|[x [X M]]]; exists x; split.
        -- apply in_seq in X; apply in_seq; pose proof (pe_params P); lia.
        -- exact M.
        -- apply targets_spec in X; apply in_seq; lia.
        -- rewrite (@localRegion_sp c x d ds (full_regs (pe_frame Params) RSP ltac:(unfold oneReg; discriminate))) in M.
           unfold localRegion in M; destruct (lookupAlloc x (allocation c)); [contradiction|exact M].
    + exact (zero_list_locals Zeros).
    + exact Init.
  - exact (pe_nlocals P).
  - exact (pe_params P).
  - apply function_allocation_good with (fd:=fd); [exact (pe_allocation P)|exact (pe_tier P)].
  - exact (pe_final_locals Params).
  - exact (pe_fit P).
  - unfold incomingSource; apply setLocs_heap.
  - intros x X; apply incoming_parameter; [exact (pe_count P)|exact X].
Qed.
Print Assumptions functionLocals_correct.
End AguaLFunctionLocals.
