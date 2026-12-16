(** Compose from the post-mmap success PC to the first madvise request.
    At the return PC, a later slot reaches its own request, and the last
    slot reaches the jobs check. These are separate machine segments. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CallHoare X64ExecutionBound
  X64MainMoves X64ELFMapping X64OutputSteps X64OutputFrame X64PrintGuard
  X64CallerSelect X64MainAdvise X64MainAdvance X64MainLoop X64MainLoopEntry.
Import X64Words X64 X64Memory X64CallHoare X64ExecutionBound X64MainMoves
  X64ELFMapping X64OutputSteps X64OutputFrame X64PrintGuard X64CallerSelect
  X64MainAdvise X64MainAdvance X64MainLoop X64MainLoopEntry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainLoopChain.

Definition BodyFile f := FileAt f 1494720 updateText /\ FileAt f 1494731 hintText.
Definition Space d := exists v, load 8 (dmem d) (callSP d) = Some v.

(** All bound, register, slot and pointer facts use the same CALL state. *)
Definition Request b base i prior out :=
  AlignedSpan base i out /\ Cursor base i out /\
  regs out RDI = lo out /\ regs out RSI = span out /\ regs out RDX = W 14 /\
  regs out RSP = callSP prior /\
  regs out R14 = regs prior R14 /\ regs out R15 = regs prior R15 /\
  load 8 (dmem out) (regs out RSP) = Some (U (site b 1498869)) /\
  dmem out = store 8 (dmem prior) (callSP prior) (U (site b 1498869)).

Local Opaque W U add sub loopExecute.

Lemma bound_request b base i d bits :
  fits base -> 0 <= i < 180 -> Cursor base i d ->
  HintAt (dmem d) b -> Space d ->
  exists out, drive loopExecute 9 (State d (site b 1498827)) bits =
    Some (State out (site b 2633440),skip (skip bits)) /\ Request b base i d out.
Proof.
  intros Fit Index Current Code Free.
  destruct (X64MainLoop.request b base i d bits Fit Index Current Code Free)
    as (Range & Run & First & Len & Flag & SP & Ret & Next).
  exists (callState (hintArgs d bits) (site b 1498869)).
  split; [exact Run|]. split; [exact Range|]. split; [exact Next|].
  split; [exact First|]. split; [exact Len|]. split; [exact Flag|].
  split; [exact SP|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Ret|reflexivity].
Qed.

Theorem first f b base d bits :
  fits base -> ImageAt f b (dmem d) -> EntryFile f -> BodyFile f ->
  Slot d 0 (W base) -> Space d ->
  exists out,
    drive loopExecute 23 (State d (site b 1498752)) bits =
      Some (State out (site b 2633440),skip (skip (skip bits))) /\
    Request b base 0 d out.
Proof.
  intros Fit Image Entry [_ Hint] Region Free.
  destruct (X64MainLoopEntry.enter f b d bits base Image Entry Region)
    as (Run & Cursor0 & _).
  destruct (bound_request b base 0 (firstData b d bits (W base)) (skip bits)
    Fit ltac:(lia) Cursor0 (hint_loaded _ _ _ Image Hint) Free) as (out & Call & Args).
  exists out. split.
  - exact (X64MainMoves.drive_more _ 14 9 _ _ _ _ _ _ Run Call).
  - exact Args.
Qed.

Theorem later f b base i d bits :
  fits base -> ImageAt f b (dmem d) -> BodyFile f ->
  0 <= i < 179 -> Cursor base i d -> Space d ->
  exists out,
    drive loopExecute 14 (State d (site b 1498869)) bits =
      Some (State out (site b 2633440),skip (skip bits)) /\
    Request b base (i+1) d out /\ U (lo out) > U (hi d).
Proof.
  intros Fit Image [Advance Hint] Index CursorAt Free.
  assert (InRange : 0 <= i < X64MainLoop.count) by (unfold X64MainLoop.count; lia).
  pose proof (hint_loaded _ _ _ Image Hint) as Code.
  destruct (resume_counter b base i d bits InRange CursorAt Code
    (update_loaded _ _ _ Image Advance)) as (Run & CursorNext & Next & _).
  rewrite (Next (proj2 Index)) in Run.
  destruct (bound_request b base (i+1) (advanced d) bits Fit ltac:(lia) CursorNext Code Free)
    as (out & Call & Args).
  exists out. split.
  - exact (X64MainMoves.drive_more _ 5 9 _ _ _ _ _ _ Run Call).
  - split; [exact Args|].
    destruct (ranges _ _ _ Fit InRange CursorAt) as (_ & Prev & _).
    destruct Args as [[New _] _].
    unfold start, stride, huge in Prev, New. lia.
Qed.

Theorem last f b base d bits :
  ImageAt f b (dmem d) -> BodyFile f -> Cursor base 179 d ->
  drive loopExecute 5 (State d (site b 1498869)) bits =
    Some (State (advanced d) (site b 1498871),bits) /\
  regs (advanced d) RBP = W 0 /\
  regs (advanced d) RSP = regs d RSP /\ regs (advanced d) R14 = regs d R14 /\
  regs (advanced d) R15 = regs d R15 /\ dmem (advanced d) = dmem d.
Proof.
  intros Image [Advance Hint] CursorAt.
  destruct (resume_counter b base 179 d bits ltac:(unfold X64MainLoop.count; lia)
    CursorAt (hint_loaded _ _ _ Image Hint) (update_loaded _ _ _ Image Advance))
    as (Run & Next & _ & Done).
  rewrite (Done eq_refl) in Run.
  split; [exact Run|]. split; [exact (proj2 (proj2 (proj2 Next)))|].
  split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.

End X64MainLoopChain.
Print Assumptions X64MainLoopChain.first X64MainLoopChain.later X64MainLoopChain.last.
