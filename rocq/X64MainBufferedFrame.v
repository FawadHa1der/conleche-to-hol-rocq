(** Recover all writes in the read-path prefix from the actual
    requests. Each drive equation is deterministic on its own bits. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64ExecutionBound
  X64ELFMapping X64OutputSteps X64MainTest32 X64MainMapRoute X64MainCloseDecode
  X64MainReadFallback X64MainReadSize X64MainReadMalloc X64MainReadNop
  X64MainReadEntry X64MainReadChain X64MainReadBytes X64MainReadWitness
  X64MainGrowNext X64MainGrowLoop X64MainGrowWitness X64MainReadComplete
  X64MainJointFrame X64MainJointStart X64MainJointEnd X64MainStreamFrame
  AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64ExecutionBound
  X64ELFMapping X64OutputSteps X64MainTest32 X64MainMapRoute X64MainCloseDecode
  X64MainReadFallback X64MainReadSize X64MainReadMalloc X64MainReadNop
  X64MainReadEntry X64MainReadChain X64MainReadBytes X64MainReadWitness
  X64MainGrowNext X64MainGrowLoop X64MainGrowWitness X64MainReadComplete
  X64MainJointFrame X64MainJointStart X64MainJointEnd X64MainStreamFrame
  AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainBufferedFrame.

Definition Buffered f b sp mode path desc input d bits ptr out closed pc rest :=
  ReadPath (statOne b sp) (mallocTwo b) (sample b input) (resizeSample b)
    (jointClose b sp) f b sp mode path desc input d bits ptr out closed pc rest.

Local Opaque W U load store readExecute closeExecute.

Lemma same_run n s bits a p tail c q tail' :
  drive readExecute n s bits = Some (State a p,tail) ->
  drive readExecute n s bits = Some (State c q,tail') -> a = c.
Proof.
  intros Left Right. rewrite Left in Right.
  exact (f_equal (fun x : option (state * Bits) =>
    match x with Some (st,_) => machine st | None => a end) Right).
Qed.

Lemma sent_frame f b sp mode path desc m d bits
    stat reply p size req stop q sent :
  StackRoom b sp -> ReadFile f -> Fallback f b sp mode path desc m d ->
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
  regs stop RAX = arena b /\
  forall x, (x < sp)%nat -> dmem sent (address x) = m (address x).
Proof.
  intros Stack (Code & SizeCode & StartCode & ReadCode)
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
  split; [exact Arena|]. intros x Below.
  rewrite Write3, AllocMem, Write2, StatMem, Write1. unfold seed.
  repeat rewrite (local_frame sp) by lia. reflexivity.
Qed.

Theorem buffered_frame f b sp mode path desc input m d bits ptr out closed pc rest :
  StackRoom b sp -> ReadFile f -> Fallback f b sp mode path desc m d ->
  Buffered f b sp mode path desc input d bits ptr out closed pc rest ->
  ptr = arena b /\
  forall x, OutsideInput b sp input x -> dmem closed (address x) = m (address x).
Proof.
  intros Stack File Initial (stat & reply & p & size & req & stop & q & sent & Trace).
  cbn zeta in Trace.
  destruct Trace as (Run1 & Args & Report & Frame & Read & Run2 & Request &
    Alloc & Returned & Run3 & _ & Streamed & _ & _ & [_ Close] & _).
  destruct (sent_frame f b sp mode path desc m d bits stat reply p size req stop q sent
    Stack File Initial Run1 Args Report Frame Read Run2 Request Alloc Returned Run3)
    as [Arena Same].
  pose proof Stack as (Low & Above & Top).
  assert (Keep : forall x, OutsideInput b sp input x -> ptr = arena b /\
      dmem out (address x) = dmem sent (address x)).
  { intros x Guard.
    exact (proj2 (stream_frame f b sp mode desc input _ _ _ _ _ _ _ _ _ x
      Stack Streamed Arena Guard)). }
  split.
  - exact (proj1 (Keep O ltac:(unfold OutsideInput; lia))).
  - intros x Guard. pose proof (proj1 Guard) as Under.
    pose proof (f_equal (fun s => dmem (machine s)) Close) as EndMem.
    change (dmem closed = ensure (dmem out) (sp+16)) in EndMem.
    rewrite EndMem, (ensure_frame sp (sp+16)%nat x _ Top ltac:(lia)).
    rewrite (proj2 (Keep x Guard)). apply Same. lia.
Qed.

End X64MainBufferedFrame.
Print Assumptions X64MainBufferedFrame.sent_frame X64MainBufferedFrame.buffered_frame.
