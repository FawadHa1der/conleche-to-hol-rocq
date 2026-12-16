(** The complete reached branch of ca_f_nanon_push. Start with the
    actual CALL boundary and use the scalar decoder for all 68 ticks.
    The returned register and represented heap match the inlined call. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64MemoryOwnership X64CompilerBin X64SetupStoreBytes
  X64CheckAPinStart X64PresizeFrame X64PresizeGroups X64PresizeReads
  X64RomNamesHead X64RomNameHead X64InternNanonBytes X64InternNanonHead
  X64NanonFindBytes AguaL AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind X64NanonFindHead X64NanonResumeNumeric
  X64NanonPersistentCall X64NanonPushBytes X64NanonPushMemory
  AguaLPhysicalArrayRegions AguaLPhysicalRegions AguaLBceState
  AguaLAbiLayout AguaLAbiInitialHeap AguaLAbiBinaryValues AguaLPresizeFrame
  AguaLCheckLoadedCapacity AguaLCheckLoadedNanonPush X64NanonPushFrame X64NanonPushReads
  X64NanonPushHead X64NanonPushInsert X64NanonPushReturn
  X64DriverNanonPush X64RomNameBytes X64ExecutionBound X64NumericExecution AguaCheckerTable AguaCheckerInlinedProgram.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64MemoryOwnership X64CompilerBin X64SetupStoreBytes
  X64CheckAPinStart X64PresizeFrame X64PresizeGroups X64PresizeReads
  X64RomNamesHead X64RomNameHead X64InternNanonBytes X64InternNanonHead
  X64NanonFindBytes AguaLTable AguaLTableFacts AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind X64NanonFindHead X64NanonResumeNumeric
  X64NanonPersistentCall X64NanonPushBytes X64NanonPushMemory
  AguaLPhysicalArrayRegions AguaLPhysicalRegions AguaLBceState
  AguaLAbiLayout AguaLAbiInitialHeap AguaLAbiBinaryValues AguaLPresizeFrame
  AguaLCheckLoadedCapacity AguaLCheckLoadedNanonPush X64NanonPushFrame X64NanonPushReads
  X64NanonPushHead X64NanonPushInsert X64NanonPushReturn
  X64DriverNanonPush X64RomNameBytes X64ExecutionBound X64NumericExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64NanonPushRun.

Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Local Opaque Nat.pow abiSz abiWords checkerTable presized load
  AguaCheckerInlinedProgram nanonPushed.

Theorem body b G input pins ret caller z :
  LayoutOk G -> layoutTable G = checkerTable -> Placed b G ->
  AtNanonPush b G (presized input pins) ret caller z ->
  PushImage b (dmem (machine z)) ->
  resume 68 (Pushed b G input pins (machine z)) z.
Proof.
  intros Layout Tab Apart Entry Image.
  pose proof (push_pc _ _ _ _ _ _ Entry) as PC.
  destruct z as [d p]. cbn [pc] in PC. subst p. cbn [machine] in Image |- *.
  apply (enter b G input pins ret caller d 63 _ Layout Tab Apart Entry Image).
  intros d1 S1. apply (counter b G input pins d d1 57 _ S1).
  intros d2 S2. apply (room b G input pins d d2 52 _ S2).
  intros d3 S3. apply (header b G input pins d d3 47 _ S3).
  intros d4 S4. apply (record_store b G input pins d d4 42 _ S4).
  intros d5 S5. apply (offset_ready b G input pins d d5 37 _ S5).
  intros d6 S6 Tag. apply (entry_words b G input pins d d6 30 _ S6 Tag).
  intros d7 S7 Tag7 Index Slot.
  apply (slot_first b G input pins d d7 26 _ S7 Tag7 Index Slot).
  intros d8 S8 Tag8. apply (slot_second b G input pins d d8 18 _ S8 Tag8).
  intros d9 S9. apply (advance b G input pins d d9 12 _ S9).
  intros d10 S10. apply (no_growth b G input pins d d10 4 _ S10).
  intros d11 S11. exact (tail_return b G input pins d d11 S11).
Qed.

Record PushResult b G input pins z t : Prop := {
  result_state : Pushed b G input pins (machine z) t;
  result_source : forall k,
    AguaL.run AguaCheckerInlinedProgram (Datatypes.S k) "nanon_push"
      [regs (machine z) RDI; regs (machine z) R8] (presized input pins) =
    AguaL.Ok ([regs (machine t) RAX],nanonPushed input pins)
}.

Theorem run_push b G input pins origin z :
  LayoutOk G -> layoutTable G = checkerTable -> Placed b G ->
  FirstPush b G input pins origin z -> PushImage b (dmem (machine z)) ->
  forall bits, exists t rest, drive numericExecute 68 z bits = Some (t,rest) /\
    PushResult b G input pins z t.
Proof.
  intros Layout Tab Apart First Image bits.
  pose proof (body b G input pins (afterAnonCall b) origin z Layout Tab Apart
    (push_entry _ _ _ _ _ _ First) Image) as Run.
  destruct (runs _ _ _ Run bits) as [t [rest [Steps Post]]].
  exists t, rest. split; [exact Steps|]. constructor; [exact Post|].
  intro k. rewrite (out_rax _ _ _ _ _ _ Post). exact (push_source _ _ _ _ _ _ First k).
Qed.

End X64NanonPushRun.
