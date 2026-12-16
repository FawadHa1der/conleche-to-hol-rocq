(** Recover the three prefix CALL stores by determinism and carry
    the upper frame through read, resize and close. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64ExecutionBound
  X64ELFMapping X64OutputSteps X64MainTest32 X64MainMapRoute X64MainCloseDecode
  X64MainReadFallback X64MainReadSize X64MainReadMalloc X64MainReadNop
  X64MainReadEntry X64MainReadChain X64MainReadBytes X64MainReadWitness
  X64MainGrowNext X64MainGrowLoop X64MainGrowWitness X64MainReadComplete
  X64MainJointFrame X64MainJointStart X64MainJointEnd X64MainStreamFrame
  X64MainBufferedFrame X64MainStreamUpper
  AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64ExecutionBound
  X64ELFMapping X64OutputSteps X64MainTest32 X64MainMapRoute X64MainCloseDecode
  X64MainReadFallback X64MainReadSize X64MainReadMalloc X64MainReadNop
  X64MainReadEntry X64MainReadChain X64MainReadBytes X64MainReadWitness
  X64MainGrowNext X64MainGrowLoop X64MainGrowWitness X64MainReadComplete
  X64MainJointFrame X64MainJointStart X64MainJointEnd X64MainStreamFrame
  X64MainBufferedFrame X64MainStreamUpper
  AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainBufferedUpper.

Local Opaque W U load store readExecute closeExecute.

Lemma sent_upper f b sp mode path desc m d bits
    stat reply p size req stop q sent :
  StackRoom b sp -> StackTop sp -> ReadFile f -> Fallback f b sp mode path desc m d ->
  let cap := wanted (low reply RAX) size in
  drive readExecute 4 (State d (site b 1498498)) bits =
    Some (State stat (site b 2633328),bits) ->
  SecondRequest f b sp mode path desc stat ->
  statOne b sp (State stat (site b 2633328)) (State reply p) ->
  BufferFrame b sp stat reply p ->
  load 8 (dmem reply) (address (sp+240)) = Some (U size) ->
  drive readExecute 10 (State reply p) bits =
    Some (State req (site b 2633376),twice bits) ->
  MallocRequest f b sp mode path desc cap req ->
  mallocTwo b (State req (site b 2633376)) (State stop q) ->
  MallocFrame b sp req stop q ->
  drive readExecute 14 (State stop q) (twice bits) =
    Some (State sent (site b 2633392),twice (twice bits)) ->
  forall x, Upper sp x -> dmem sent (address x) = m (address x).
Proof.
  intros Stack High (Code & SizeCode & StartCode & ReadCode)
    Input cap Run1 Args [_ Report] Frame Read Run2 Request [_ [_ Alloc]] Returned Run3.
  pose proof Stack as (Low & Above & Top).
  assert (Bound : Z.of_nat (sp+48) < wordModulus) by lia.
  pose proof (f_equal (fun s => regs (machine s) RAX) Alloc) as Arena.
  change (regs stop RAX = arena b) in Arena.
  assert (Nonzero : regs stop RAX <> W 0).
  { intro Null. apply (f_equal U) in Null. rewrite Arena, (arena_value b sp Stack), U_W in Null.
    change (2642696+b = 0) in Null. lia. }
  destruct (fallback_request f b sp mode path desc m d bits Low Above Bound Code Input)
    as (a & A & _ & Write1).
  destruct (second_return f b sp mode path desc stat reply p bits Low Above Bound SizeCode
    Args Frame (ex_intro _ _ Read)) as (sz & c & _ & C & _ & Write2).
  destruct (proj2 (malloc_return f b sp mode path desc cap req stop q (twice bits)
    Low Above Bound StartCode ReadCode Request Returned) Nonzero) as (e & E & _ & Write3).
  pose proof (same_run _ _ _ _ _ _ _ _ _ Run1 (lift_close _ _ _ _ A)) as Ea.
  pose proof (same_run _ _ _ _ _ _ _ _ _ Run2 (lift_close _ _ _ _ C)) as Ec.
  pose proof (same_run _ _ _ _ _ _ _ _ _ Run3 E) as Ee.
  rewrite <- Ea in Write1. rewrite <- Ec in Write2. rewrite <- Ee in Write3.
  pose proof (f_equal (fun s => dmem (machine s)) Alloc) as AllocMem.
  change (dmem stop = dmem req) in AllocMem.
  pose proof (f_equal (fun s => dmem (machine s)) Report) as StatMem.
  change (dmem reply = seed (dmem stat) (sp+240) (W 1)) in StatMem.
  intros x Range.
  rewrite Write3, AllocMem, Write2, StatMem, Write1. unfold seed.
  repeat rewrite (upper_store sp) by (try assumption; lia). reflexivity.
Qed.

Theorem buffered_upper f b sp mode path desc input m d bits ptr out closed pc rest :
  StackRoom b sp -> StackTop sp -> ReadFile f -> Fallback f b sp mode path desc m d ->
  Buffered f b sp mode path desc input d bits ptr out closed pc rest ->
  forall x, Upper sp x -> dmem closed (address x) = m (address x).
Proof.
  intros Stack Top File Initial (stat & reply & p & size & req & stop & q & sent & Trace).
  cbn zeta in Trace.
  destruct Trace as (Run1 & Args & Report & Frame & Read & Run2 & Request &
    Alloc & Returned & Run3 & _ & Streamed & _ & _ & [_ Close] & _).
  intros x Range.
  pose proof (sent_upper f b sp mode path desc m d bits stat reply p size req stop q sent
    Stack Top File Initial Run1 Args Report Frame Read Run2 Request Alloc Returned Run3 x Range)
    as Same.
  pose proof (f_equal (fun s => dmem (machine s)) Close) as EndMem.
  change (dmem closed = ensure (dmem out) (sp+16)) in EndMem.
  rewrite EndMem, (upper_ensure sp (sp+16)%nat x _ Top Range ltac:(lia)).
  rewrite (stream_upper _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Top Range (proj1 Stack) Streamed).
  exact Same.
Qed.

End X64MainBufferedUpper.
Print Assumptions X64MainBufferedUpper.buffered_upper.
