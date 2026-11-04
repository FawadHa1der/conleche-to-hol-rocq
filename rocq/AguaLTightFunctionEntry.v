(** Full actual tier/parameter/local initialization with exact memory
    footprint, including frameless functions and selective zeroing. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaL AguaLGenContract AguaLCompileContext AguaLTier AguaLLocalState AguaLDefAssignEntry
  AguaLFunctionAllocationFacts AguaLFunctionTierFacts AguaLFunctionEntry AguaLCopyResultsContract
  AguaLParameterEntry AguaLFunctionLocals AguaLTierEntry AguaLTierEntryState AguaLZeroEntry AguaLFullFunctionEntry AguaLTightFunctionLocals.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame AguaLGenContract AguaLCompileContext
  AguaLTier AguaLLocalState AguaLDefAssignEntry AguaLFunctionAllocationFacts AguaLFunctionTierFacts AguaLFunctionEntry
  AguaLCopyResultsContract AguaLParameterEntry AguaLFunctionLocals AguaLTierEntry AguaLTierEntryState AguaLZeroEntry AguaLFullFunctionEntry AguaLTightFunctionLocals.
Set Implicit Arguments.
Module AguaLTightFunctionEntry.
Record TightFunctionEntryResult c fd l d vs t : Prop := {
  tfe_frame : FullFrame (initializationRegisters c fd) (tightEntryMemory c fd d) d t;
  tfe_locals : LocalsAt c (entrySource fd l vs) t;
  tfe_initialized : Initialized (AguaL.nparams fd) (AguaL.nlocals fd) (AguaL.body fd)
    vs (AguaL.heap l) (entrySource fd l vs);
  tfe_cached : CachedTier (exprContext c) (entrySource fd l vs) t
}.
Theorem function_initialization_tight c fd l d vs : ParameterEntryPre c fd l d vs ->
  Triple (functionInitialization c fd) (fun t=>t=d) (fun t=>TightFunctionEntryResult c fd l d vs t).
Proof.
  intro P; unfold functionInitialization; destruct (tierVariable c) as [x|] eqn:Tier.
  - eapply triple_bind; [apply tierEntry_value; exact Tier|].
    intros mid Cache; eapply triple_weaken; [intros t E; exact E| |apply function_locals_tight; eapply parameter_pre_tier;
      [exact P|exact Tier|exact (rv_frame Cache)]].
    intros t Rest; constructor.
    + eapply full_weaken; [| |eapply full_trans; [apply full_from_register with (B:=fun _=>False); exact (rv_frame Cache)|exact (tfl_frame Rest)]].
      * intros r R; exact R.
      * intros q [No|[y [Y M]]]; [contradiction|]. exists y; split; [exact Y|].
        rewrite (@localRegion_sp c y d mid (rf_regs (rv_frame Cache) RSP ltac:(unfold oneReg; discriminate))) in M.
        exact M.
    + exact (tfl_locals Rest).
    + exact (tfl_initialized Rest).
    + intros y Y; change (tierVariable c=Some y) in Y; rewrite Tier in Y; inversion Y; subst y.
      rewrite (full_regs (tfl_frame Rest) RSI), (rv_value Cache).
      * destruct (@tier_argument_input c fd l d vs x P Tier) as [X Arg].
        destruct (tfl_initialized Rest) as [Heap [Params Zeros]]; rewrite Arg,(Params x X); reflexivity.
      * apply entry_registers_tier_free; [apply function_allocation_good with (fd:=fd); [exact (pe_allocation P)|exact (pe_tier P)]|
          rewrite Tier; discriminate].
  - unfold tierEntry; rewrite Tier; cbn [app]; eapply triple_weaken; [intros t E; exact E| |apply function_locals_tight; exact P].
    intros t Rest; constructor.
    + eapply full_weaken; [intros r R; right; exact R|intros q Q; exact Q|exact (tfl_frame Rest)].
    + exact (tfl_locals Rest).
    + exact (tfl_initialized Rest).
    + intros x X; change (tierVariable c=Some x) in X; rewrite Tier in X; discriminate.
Qed.
Print Assumptions function_initialization_tight.
End AguaLTightFunctionEntry.
