(** The same saved registers, byte stream and final print request
    yield ordered source obligations. Page rounding is a property of
    the modeled mapping reply. Services still need external semantics. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64ELFMapping X64ELFMainCall X64NumericExecution
  X64CallerExecution X64PrintGuard X64MainMoves X64MainTail X64MainCalleeSaves
  X64OutputSteps X64OutputService X64OutputServiceModel X64PLTDispatch X64MainReadNop
  X64MainJointWitness X64MainRegionFrame X64MainEntryMemory X64MainBufferedABI
  X64MainBufferedEntry X64MainStreamUpper X64MainEntryUpper X64MainSavedEntry
  AguaLELFMainCall AguaLELFWholeImage AguaLCheckerImage AguaLDriverPhaseHeap
  AguaLSourceOutput AguaLELFSourceOutput AguaLELFPrintRequest AguaLELFPrintBytes AguaLELFMainReturn
  AguaLELFJointImage AguaLELFBufferedExecution AguaLELFBufferedProtected
  AguaLELFBufferedGuard AguaLELFBufferedRequest AguaLELFBufferedExit
  X64MainLoop X64MainReadBytes AguaLELFLoadedSource AguaLELFBufferedOutput.
Import ListNotations X64Words X64 X64ExecutionBound X64ELFMapping X64ELFMainCall X64NumericExecution
  X64CallerExecution X64PrintGuard X64MainMoves X64MainTail X64MainCalleeSaves
  X64OutputSteps X64OutputService X64OutputServiceModel X64PLTDispatch X64MainReadNop
  X64MainJointWitness X64MainRegionFrame X64MainEntryMemory X64MainBufferedABI
  X64MainBufferedEntry X64MainStreamUpper X64MainEntryUpper X64MainSavedEntry
  AguaLELFMainCall AguaLELFWholeImage AguaLCheckerImage AguaLDriverPhaseHeap
  AguaLSourceOutput AguaLELFSourceOutput AguaLELFPrintRequest AguaLELFPrintBytes AguaLELFMainReturn
  AguaLELFJointImage AguaLELFBufferedExecution AguaLELFBufferedProtected
  AguaLELFBufferedGuard AguaLELFBufferedRequest AguaLELFBufferedExit.
Import X64MainLoop X64MainReadBytes AguaLELFLoadedSource.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFBufferedSource.

Local Opaque W U checkerText filePins jointFile saveCaller sourceLine statusOf lineBytes
  readExecute numericExecute.

Definition AlignedRun f value sp mode path desc input d bits rs target pins :=
  exists caller tail entry steps final rest next branch n out last l,
    let first := State caller (site 4194304 1498871) in
    let called := dispatched value (machine branch) out in
    Reached f 4194304 value sp mode path desc input d bits caller tail entry /\
    U (regs entry R8) = Z.of_nat (allocBase 4194304 input) /\
    U (regs entry R8) mod 4096 = 0 /\ regs entry R9 = W regionSize /\
    BufferedABI 4194304 sp input pins checkerText entry /\
    CallerWords sp rs target (dmem entry) /\
    AguaLELFBufferedExecution.Returned 4194304 sp input pins caller tail entry /\
    drive readExecute 10 first tail = Some (State entry (startPC 4194304),tail) /\
    drive numericExecute steps (State entry (startPC 4194304)) tail = Some (final,rest) /\
    drive readExecute (10+steps) first tail = Some (final,rest) /\
    Protected f 4194304 value sp input pins (dmem d) rs entry final /\
    drive readExecute (10+steps+10) first tail = Some (State next (printPC 4194304),rest) /\
    Nonvolatile rs next /\
    drive readExecute (10+steps+(10+5)) first tail = Some (branch,skip (skip rest)) /\
    Branched f 4194304 value sp input pins (dmem d) entry final branch /\
    (n <= 25)%nat /\
    drive readExecute (10+steps+(10+5)+n) first tail = Some (out,last) /\
    drive readExecute (10+steps+(10+5)+n+1) first tail = Some (called,last) /\
    Request f value sp entry input pins final branch out l /\
    (AcceptRequest out -> Agreement input pins) /\
    Exit input pins final branch called target l /\
    (exists resumed m result remaining, model value called (lineBytes l) resumed /\
      (m <= 4)%nat /\ drive readExecute m resumed last = Some (State result target,remaining) /\
      regs result RAX = W (statusOf l) /\ ReturnedCode input pins final result).

Lemma keep f value sp mode path desc input d bits rs target pins :
  Reserve 4194304 sp input ->
  AguaLELFBufferedOutput.Through f value sp mode path desc input d bits rs target pins ->
  AlignedRun f value sp mode path desc input d bits rs target pins.
Proof.
  intros Room (caller & tail & entry & steps & final & rest & next & branch &
    n & out & last & l & Trace).
  cbv zeta in Trace.
  destruct Trace as (Path & ABI & Saved & Back & Start & Num & Run & ProtectedRun &
    Restore & Words & Reach & Select & Cost & Send & Jump & RequestAt & Finish).
  destruct (reached_page _ _ _ _ _ _ _ _ _ _ _ _ _ Room Path) as (Base & Aligned & Size).
  assert (Small : Z.of_nat (List.length input) < halfModulus).
  { destruct Room as [(_ & _ & Top) [Space _]]. unfold amount in Space.
    unfold wordModulus in Top. unfold halfModulus. lia. }
  exists caller,tail,entry,steps,final,rest,next,branch,n,out,last,l. cbv zeta.
  split; [exact Path|]. split; [exact Base|]. split; [exact Aligned|]. split; [exact Size|].
  split; [exact ABI|]. split; [exact Saved|]. split; [exact Back|].
  split; [exact Start|]. split; [exact Num|]. split; [exact Run|]. split; [exact ProtectedRun|].
  split; [exact Restore|]. split; [exact Words|]. split; [exact Reach|]. split; [exact Select|].
  split; [exact Cost|]. split; [exact Send|]. split; [exact Jump|]. split; [exact RequestAt|].
  split; [|exact Finish]. intro Accept.
  exact (AguaLELFLoadedSource.completed _ _ Small
    (proj2 (proj1 (proj1 (proj2 (proj1 RequestAt))) Accept))).
Qed.

Theorem from_image f value sp mode path desc input d bits rs target :
  Image f -> FileRanges f -> Reserve 4194304 sp input -> StackTop sp -> jobs mode < 2 ->
  CallerWords sp rs target (dmem d) ->
  AlignedRun f value sp mode path desc input d bits rs target (filePins f).
Proof.
  intros File Ranges Room Top Few Saved.
  exact (keep _ _ _ _ _ _ _ _ _ _ _ _ Room
    (AguaLELFBufferedOutput.through_image _ _ _ _ _ _ _ _ _ _ _ File Ranges Room Top Few Saved)).
Qed.

Theorem original f value sp mode path desc input d bits rs target :
  Reserve 4194304 sp input -> StackTop sp -> jobs mode < 2 ->
  AlignedRun (jointFile (octet f)) value sp mode path desc input (saveCaller sp rs target d)
    bits rs target (filePins f).
Proof.
  intros Room Top Few.
  exact (keep _ _ _ _ _ _ _ _ _ _ _ _ Room
    (AguaLELFBufferedOutput.original_output f value sp mode path desc input d bits rs target Room Top Few)).
Qed.
End AguaLELFBufferedSource.
Print Assumptions AguaLELFBufferedSource.from_image AguaLELFBufferedSource.original.
