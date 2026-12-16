(** One execution from prepared buffered fallback through serial checker,
    decoded print dispatch and return. The service model consumes no
    additional choice bits. No assumption about the checker result or
    successful decoding is made. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64ELFMapping X64ELFMainCall X64NumericExecution
  X64CallerExecution X64PrintGuard X64MainMoves X64MainTail X64MainCalleeSaves
  X64OutputSteps X64OutputService X64OutputServiceModel X64PLTDispatch X64MainReadNop
  X64MainJointWitness X64MainRegionFrame X64MainEntryMemory X64MainBufferedABI
  X64MainBufferedEntry X64MainStreamUpper X64MainEntryUpper X64MainSavedEntry
  AguaLELFMainCall AguaLELFWholeImage AguaLCheckerImage AguaLDriverPhaseHeap
  AguaLSourceOutput AguaLELFPrintRequest AguaLELFPrintBytes AguaLELFMainReturn
  AguaLELFJointImage AguaLELFBufferedExecution AguaLELFBufferedProtected
  AguaLELFBufferedGuard AguaLELFBufferedRequest AguaLELFBufferedExit.
Import ListNotations X64Words X64 X64ExecutionBound X64ELFMapping X64ELFMainCall X64NumericExecution
  X64CallerExecution X64PrintGuard X64MainMoves X64MainTail X64MainCalleeSaves
  X64OutputSteps X64OutputService X64OutputServiceModel X64PLTDispatch X64MainReadNop
  X64MainJointWitness X64MainRegionFrame X64MainEntryMemory X64MainBufferedABI
  X64MainBufferedEntry X64MainStreamUpper X64MainEntryUpper X64MainSavedEntry
  AguaLELFMainCall AguaLELFWholeImage AguaLCheckerImage AguaLDriverPhaseHeap
  AguaLSourceOutput AguaLELFPrintRequest AguaLELFPrintBytes AguaLELFMainReturn
  AguaLELFJointImage AguaLELFBufferedExecution AguaLELFBufferedProtected
  AguaLELFBufferedGuard AguaLELFBufferedRequest AguaLELFBufferedExit.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFBufferedOutput.

Local Opaque W U checkerText filePins jointFile saveCaller sourceLine statusOf lineBytes
  readExecute numericExecute.

Definition Through f value sp mode path desc input d bits rs target pins :=
  exists caller tail entry steps final rest next branch n out last l,
    let first := State caller (site 4194304 1498871) in
    let called := dispatched value (machine branch) out in
    Reached f 4194304 value sp mode path desc input d bits caller tail entry /\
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
    Exit input pins final branch called target l /\
    (exists resumed m result remaining, model value called (lineBytes l) resumed /\
      (m <= 4)%nat /\ drive readExecute m resumed last = Some (State result target,remaining) /\
      regs result RAX = W (statusOf l) /\ ReturnedCode input pins final result).

Theorem through_image f value sp mode path desc input d bits rs target :
  Image f -> FileRanges f -> Reserve 4194304 sp input -> StackTop sp -> jobs mode < 2 ->
  CallerWords sp rs target (dmem d) ->
  Through f value sp mode path desc input d bits rs target (filePins f).
Proof.
  intros File Ranges Room Top Few Saved.
  pose proof (proj1 File) as Guard.
  destruct (proj1 (whole_slices f checkerText Guard checker_extent))
    as [Binary _ _ Pins Size].
  destruct (saved_abi f checkerText (filePins f) 4194304 value sp mode path desc input d
    bits rs target Binary checker_extent Pins Size Ranges Room Few Top Saved)
    as (caller & tail & entry & Path & ABI & Preserved).
  pose proof Path as (closed0 & closed & q & left & _ & _ & Issue & _ & Tracked).
  pose proof (proj1 Issue) as Start.
  destruct (protected_return f 4194304 value sp input (filePins f) (dmem d) rs target
    entry tail Guard Room Top Size Tracked ABI Preserved)
    as (steps & final & rest & Run & ProtectedRun).
  pose proof (X64MainMoves.drive_more readExecute 10 steps _ _ _ _ _ _ Start
    (lift_numeric _ _ _ _ Run)) as Check.
  pose proof (proj1 ProtectedRun) as Return.
  destruct (buffered_guard _ _ _ _ _ _ _ _ _ _ rest Guard (proj1 Room) Top ProtectedRun)
    as (next & branch & Tail & Restored & ToBranch & Choice).
  pose proof (X64MainMoves.drive_more _ _ _ _ _ _ _ _ _ Check
    (lift_numeric _ _ _ _ Tail)) as Popped.
  pose proof (X64MainMoves.drive_more _ _ _ _ _ _ _ _ _ Check
    (lift_numeric _ _ _ _ ToBranch)) as Reach.
  destruct (buffered_request _ _ _ _ _ _ _ _ _ rest File (proj1 Room) Top Return Choice)
    as (n & out & last & l & Cost & Emit & Dispatch & Asked).
  pose proof (X64MainMoves.drive_more _ _ _ _ _ _ _ _ _ Reach Emit) as Send.
  pose proof (X64MainMoves.drive_more _ _ _ _ _ _ _ _ _ Send Dispatch) as Jump.
  pose proof (buffered_exit _ _ _ _ _ _ _ _ _ _ target (dmem d)
    (proj2 (proj2 (proj2 Ranges))) Return Choice Asked (proj2 Preserved)) as Finish.
  exists caller,tail,entry,steps,final,rest,next,branch,n,out,last,l. cbv zeta.
  split; [exact Path|]. split; [exact ABI|]. split; [exact Preserved|]. split.
  { exists steps,final,rest. split; [exact Run|]. split; [exact Check|]. split; [exact Return|].
    split; [exact (proj1 (proj2 ProtectedRun))|exact (checker_reply _ _ _ _ _ _ _ _ _ _ _ Return)]. }
  split; [exact Start|]. split; [exact Run|]. split; [exact Check|]. split; [exact ProtectedRun|].
  split; [exact Popped|]. split; [exact Restored|]. split; [exact Reach|]. split; [exact Choice|].
  split; [exact Cost|]. split; [exact Send|]. split; [exact Jump|]. split; [exact Asked|].
  split; [exact Finish|].
  destruct Finish as [[stop Pre] Every].
  destruct (Every stop Pre) as (resumed & Ret & Frame & EndRun).
  destruct (EndRun last) as (m & result & remaining & Limit & _ & Execute & _ & Code & _ & _ & Source).
  exists resumed,m,result,remaining. split.
  - exact (conj (proj1 (proj2 (proj2 (proj2 Asked)))) Frame).
  - exact (conj Limit (conj Execute (conj Code Source))).
Qed.

Theorem joint_output other value sp mode path desc input d bits rs target :
  Reserve 4194304 sp input -> StackTop sp -> jobs mode < 2 ->
  Through (jointFile other) value sp mode path desc input (saveCaller sp rs target d)
    bits rs target (filePins (jointFile other)).
Proof.
  intros Room Top Few. destruct (joint_image other) as (File & _ & Ranges).
  exact (through_image _ _ _ _ _ _ _ _ _ _ _ File Ranges Room Top Few
    (save_caller sp rs target d Top)).
Qed.

Corollary original_output f value sp mode path desc input d bits rs target :
  Reserve 4194304 sp input -> StackTop sp -> jobs mode < 2 ->
  Through (jointFile (octet f)) value sp mode path desc input (saveCaller sp rs target d)
    bits rs target (filePins f).
Proof.
  intros Room Top Few. rewrite <- (joint_pins f).
  exact (joint_output (octet f) value sp mode path desc input d bits rs target Room Top Few).
Qed.

End AguaLELFBufferedOutput.
Print Assumptions AguaLELFBufferedProtected.protected_return
  AguaLELFBufferedGuard.buffered_guard AguaLELFBufferedRequest.buffered_request
  AguaLELFBufferedExit.buffered_exit AguaLELFBufferedOutput.through_image
  AguaLELFBufferedOutput.joint_output AguaLELFBufferedOutput.original_output.
