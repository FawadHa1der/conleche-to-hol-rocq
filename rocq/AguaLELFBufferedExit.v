(** An arbitrary output implementation which presents the return
    opcode and its frame lets the decoded machine finish with the
    source status. The pre-RET frame is inhabited by the existing
    return instruction in the image. This does not implement libc. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64ELFMapping X64ELFMainCall X64MainMoves
  X64OutputSteps X64OutputFrame X64OutputBytes X64OutputBoundary X64OutputReturn
  X64MainReadNop X64MainReturnFrame X64PLTDispatch X64OutputService X64OutputServiceModel
  X64OutputServiceRet X64MainEntryMemory AguaLELFMainCall AguaLNumericChecker AguaLDriverPhases
  AguaLDriverPhaseHeap AguaLProcessStatus AguaLELFPending AguaLSourceOutput AguaLELFOutput
  AguaLELFMainReturn AguaLELFBufferedGuard AguaLELFBufferedRequest.
Import ListNotations X64Words X64 X64ExecutionBound X64ELFMapping X64ELFMainCall X64MainMoves
  X64OutputSteps X64OutputFrame X64OutputBytes X64OutputBoundary X64OutputReturn
  X64MainReadNop X64MainReturnFrame X64PLTDispatch X64OutputService X64OutputServiceModel
  X64OutputServiceRet X64MainEntryMemory AguaLELFMainCall AguaLNumericChecker AguaLDriverPhases
  AguaLDriverPhaseHeap AguaLProcessStatus AguaLELFPending AguaLSourceOutput AguaLELFOutput
  AguaLELFMainReturn AguaLELFBufferedGuard AguaLELFBufferedRequest.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFBufferedExit.

Local Opaque W U site readExecute sourceLine statusOf allocBase allocSize inputAddr pinPointer.

Lemma status_at_buffer sp input pins entry final branch out l result :
  CheckerReturn 4194304 (allocBase 4194304 input) allocSize (inputAddr 4194304)
    (pinPointer 4194304) sp input pins entry (returnPC 4194304) final ->
  Corresponds input pins 4194304 (machine final) (machine branch) out l ->
  regs result RAX = W (statusOf l) ->
  ReturnedCode input pins final result.
Proof.
  intros Return [_ [_ [Status _]]] Value.
  unfold ReturnedCode. cbv zeta. rewrite Value,status_word,<- Status.
  exact (AguaLProcessStatus.exact_status _ _ _ _ _ _
    (phase_observation _ _ _ _ _ _ _ _ _ _ _ Return)
    (checker_reply _ _ _ _ _ _ _ _ _ _ _ Return)
    (verdict _ _ _ _ _ _ _ _ _ _ _ Return)).
Qed.

Definition Exit input pins final branch called target l :=
  (exists stop, BeforeRet called stop) /\
  forall stop, BeforeRet called stop ->
    exists resumed, OneRet stop resumed /\ Restores 4194304 called resumed /\
      forall bits, exists m result tail, (m <= 4)%nat /\
        drive readExecute 1 stop bits = Some (resumed,bits) /\
        drive readExecute m resumed bits = Some (State result target,tail) /\
        drive readExecute (1+m) stop bits = Some (State result target,tail) /\
        regs result RAX = W (statusOf l) /\
        regs result RSP = add (add (regs (machine branch) RSP) (W 8)) (W 8) /\
        dmem result = dmem (machine resumed) /\ ReturnedCode input pins final result.

Lemma before_ret f called :
  FileAt f 1495782 returnAccept ->
  ImageAt f 4194304 (dmem (machine called)) -> exists stop, BeforeRet called stop.
Proof.
  intros File Image.
  exists (State (machine called) (site 4194304 1499878)).
  split.
  - exact (to_bytes f _ _ 1499878 1495782 returnAccept Image File
      ltac:(intros i I; change (i<1)%nat in I; unfold Offsets; lia)).
  - split; [reflexivity|]. split; intros; reflexivity.
Qed.

Theorem buffered_exit f value sp entry input pins final branch out l target old :
  FileAt f 1495782 returnAccept ->
  CheckerReturn 4194304 (allocBase 4194304 input) allocSize (inputAddr 4194304)
    (pinPointer 4194304) sp input pins entry (returnPC 4194304) final ->
  Branched f 4194304 value sp input pins old entry final branch ->
  Request f value sp entry input pins final branch out l ->
  Incoming sp (dmem entry) target ->
  Exit input pins final branch (dispatched value (machine branch) out) target l.
Proof.
  intros File Return (_ & _ & Arg1 & Arg2 & _)
    ([Match _] & _ & Saved & Payload & After & Result & Restore) Original.
  split; [exact (before_ret f (dispatched value (machine branch) out) File After)|].
  intros stop Pre. destruct (pop_frame _ _ Saved Pre) as (resumed & Ret & Restored).
  exists resumed. split; [exact Ret|]. split; [exact Restored|].
  intro bits.
  destruct (finish_output 4194304 (machine branch) out resumed target bits Result
    (Restore target resumed Original Restored)) as (m & e & tail & Bound & Run & Status & SP & Mem).
  rewrite (output_status _ _ Arg1 Arg2), (proj1 (proj2 (proj2 Match))) in Status.
  pose proof (plt_read _ _ _ _ (Ret bits)) as First.
  pose proof (output_read _ _ _ _ Run) as Finish.
  exists m,e,tail. split; [exact Bound|]. split; [exact First|]. split; [exact Finish|].
  split; [exact (X64MainMoves.drive_more _ _ _ _ _ _ _ _ _ First Finish)|].
  split; [exact Status|]. split; [exact SP|]. split; [exact Mem|].
  exact (status_at_buffer _ _ _ _ _ _ _ _ _ Return Match Status).
Qed.

End AguaLELFBufferedExit.
