(** Parameter stores and selective zeroing with precisely unallocated
    stack slots. Allocated locals are represented only in registers. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaL AguaLGenContract AguaLCompileContext AguaLLocalTarget AguaLLocalState AguaLFunctionAllocationFacts
  AguaLDefAssign AguaLDefAssignEntry AguaLFunctionEntry AguaLZeroEntry AguaLPartialInitialization AguaLParameterState
  AguaLCopyResultsContract AguaLParameterEntry AguaLFunctionLocals AguaLTightParameterEntry.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame AguaLGenContract AguaLCompileContext
  AguaLLocalTarget AguaLLocalState AguaLFunctionAllocationFacts AguaLDefAssign AguaLDefAssignEntry AguaLFunctionEntry
  AguaLZeroEntry AguaLPartialInitialization AguaLParameterState AguaLCopyResultsContract AguaLParameterEntry AguaLFunctionLocals AguaLTightParameterEntry.
Set Implicit Arguments.
Module AguaLTightFunctionLocals.
Definition tightEntryMemory c fd d := localSetMem c d (seq 0 (AguaL.nlocals fd)).
Record TightFunctionLocalsResult c fd l d vs t : Prop := {
  tfl_frame : FullFrame (entryRegisters c fd) (tightEntryMemory c fd d) d t;
  tfl_locals : LocalsAt c (entrySource fd l vs) t;
  tfl_initialized : Initialized (AguaL.nparams fd) (AguaL.nlocals fd) (AguaL.body fd)
    vs (AguaL.heap l) (entrySource fd l vs)
}.
Theorem function_locals_tight c fd l d vs : ParameterEntryPre c fd l d vs ->
  Triple (parameterEntry c fd++localEntry c fd) (fun t=>t=d)
    (fun t=>TightFunctionLocalsResult c fd l d vs t).
Proof.
  intro P; eapply triple_bind; [apply parameter_entry_tight; exact P|].
  intros ds Params; eapply triple_weaken; [intros t E; exact E| |apply localEntry_correct with (vs:=vs) (m:=AguaL.heap l)].
  - intros t [Zeros Init]; constructor.
    + eapply full_weaken; [| |eapply full_trans; [exact (tpe_frame Params)|exact (zero_list_frame Zeros)]].
      * intros r R; exact R.
      * intros q [[x [X M]]|[x [X M]]]; exists x; split.
        -- apply in_seq in X; apply in_seq; pose proof (pe_params P); lia.
        -- exact M.
        -- apply targets_spec in X; apply in_seq; lia.
        -- rewrite (@localRegion_sp c x d ds (full_regs (tpe_frame Params) RSP ltac:(unfold oneReg; discriminate))) in M.
           exact M.
    + exact (zero_list_locals Zeros).
    + exact Init.
  - exact (pe_nlocals P).
  - exact (pe_params P).
  - apply function_allocation_good with (fd:=fd); [exact (pe_allocation P)|exact (pe_tier P)].
  - exact (tpe_locals Params).
  - exact (pe_fit P).
  - unfold incomingSource; apply setLocs_heap.
  - intros x X; apply incoming_parameter; [exact (pe_count P)|exact X].
Qed.
Print Assumptions function_locals_tight.
End AguaLTightFunctionLocals.
