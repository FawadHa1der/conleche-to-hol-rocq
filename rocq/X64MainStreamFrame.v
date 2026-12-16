(** A pointwise frame for the sample reader and reallocator.
    The reader appends at the same address across growth. The
    pointwise equality follows from the model service steps. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes X64ExecutionBound
  X64ELFMapping X64OutputSteps X64MainReadNop X64MainReadBytes X64MainReadLoop
  X64MainReadWitness X64MainGrowCall X64MainGrowNext X64MainGrowLoop X64MainGrowWitness
  X64MainJointFrame AguaLPhysicalLayout AguaLPhysicalMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes X64ExecutionBound
  X64ELFMapping X64OutputSteps X64MainReadNop X64MainReadBytes X64MainReadLoop
  X64MainReadWitness X64MainGrowCall X64MainGrowNext X64MainGrowLoop X64MainGrowWitness
  X64MainJointFrame AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainStreamFrame.

Definition OutsideInput b sp input (x : nat) :=
  Z.of_nat x < Z.of_nat sp /\
  (Z.of_nat x < 2642696+b \/ 2642696+b + amount input <= Z.of_nat x).

Local Opaque W U store load readExecute.

Lemma local_frame sp y x m v :
  Z.of_nat (sp+248) < wordModulus -> (x < sp /\ sp <= y <= sp+240)%nat ->
  store 8 m (address y) v (address x) = m (address x).
Proof.
  intros Top Range. apply store_outside.
  intros i I. rewrite address_offset. intro Eq. apply (f_equal U) in Eq.
  rewrite !address_value in Eq by lia. lia.
Qed.

Lemma ensure_frame sp y x m :
  Z.of_nat (sp+248) < wordModulus -> (x < sp /\ sp <= y <= sp+240)%nat ->
  ensure m y (address x) = m (address x).
Proof.
  intros Top Range. unfold ensure. destruct (load 8 m (address y)); [reflexivity|].
  exact (local_frame sp y x m (U (W 0)) Top Range).
Qed.

Lemma arena_value b sp :
  StackRoom b sp -> U (arena b) = 2642696+b.
Proof.
  intros (Low & Above & Top). unfold arena. rewrite U_W. apply Z.mod_small. lia.
Qed.

Lemma delivered_frame f b sp jobs desc cap ptr xs sent bytes ys stop p x :
  StackRoom b sp -> X64MainGrowNext.Cursor f b sp jobs desc cap ptr xs sent ->
  Delivered (sample b bytes) b sp ptr xs ys sent stop p ->
  ptr = arena b -> OutsideInput b sp (xs ++ ys) x ->
  dmem stop (address x) = dmem sent (address x).
Proof.
  intros Stack (Req & Base & Room & Short) [(_ & _ & _ & Event) _] Ptr [BelowX Outside].
  pose proof (f_equal machine Event) as E.
  change (stop = filled sent ys) in E. subst stop.
  change (inject (dmem sent) (regs sent RSI) ys (address x) = dmem sent (address x)).
  destruct (request_bounds _ _ _ _ _ _ _ _ _ Req Short) as [Dest _].
  pose proof (proj2 (proj2 Stack)) as Top.
  pose proof (proj1 Stack) as Low.
  rewrite amount_app in Outside. unfold Below in Room.
  rewrite Ptr, (arena_value b sp Stack) in Room.
  apply outside. rewrite address_value by lia. rewrite Dest, Ptr. unfold offset.
  rewrite (arena_value b sp Stack), U_W. unfold amount in *. rewrite Z.mod_small by lia. lia.
Qed.

Lemma continue_frame f b sp mode desc cap ptr zs stop p bits cap' ptr' next later x :
  StackRoom b sp ->
  Continue (resizeSample b) f b sp mode desc cap ptr zs stop p bits cap' ptr' next later ->
  ptr = arena b -> OutsideInput b sp zs x ->
  ptr' = arena b /\ dmem next (address x) = dmem stop (address x).
Proof.
  intros Stack Step Ptr [Under Outside].
  pose proof (proj2 (proj2 Stack)) as Top.
  destruct Step as [n Gap Run Write|req reply q n Exact Run Args Push Event Frame OK Back Store].
  - split; [exact Ptr|]. rewrite Write. apply (local_frame sp); lia.
  - destruct Event as [_ [prefix [Size [_ [_ EventEq]]]]].
    pose proof (f_equal machine EventEq) as E.
    change (reply = rehome b req prefix) in E. subst reply.
    destruct Args as (_ & _ & _ & Count & _).
    change (amount prefix = U (regs req R14)) in Size. rewrite Count in Size.
    split; [reflexivity|].
    rewrite Store, (local_frame sp sp x _ _ Top ltac:(lia)).
    change (inject (dmem req) (arena b) prefix (address x) = dmem stop (address x)).
    rewrite outside.
    + rewrite Push. apply (local_frame sp); lia.
    + rewrite address_value by lia. rewrite (arena_value b sp Stack). lia.
Qed.

Lemma stream_amount act grow f b sp jobs desc cap ptr xs sent bits input result out rest :
  Stream act grow f b sp jobs desc cap ptr xs sent bits input result out rest ->
  amount xs <= amount input.
Proof.
  intro Trace. induction Trace as
    [c a prefix readState bs reply q finish Ready Reply Run Write
    |c a prefix readState bs chunk stop p cap' ptr' next later fileBytes addr finish tail
      Ready Reply Pos Bound Step Sub IH].
  - lia.
  - rewrite amount_app in IH. pose proof (amount_nonneg chunk). lia.
Qed.

Lemma stream_frame f b sp jobs desc bytes cap ptr xs sent bits input result out rest x :
  StackRoom b sp ->
  Stream (sample b bytes) (resizeSample b) f b sp jobs desc cap ptr xs sent bits input result out rest ->
  ptr = arena b -> OutsideInput b sp input x ->
  amount xs <= amount input /\ result = arena b /\
  dmem out (address x) = dmem sent (address x).
Proof.
  intros Stack Trace.
  pose proof (proj2 (proj2 Stack)) as Top.
  induction Trace as
    [c a prefix readState bs reply q finish Ready Reply Run Write
    |c a prefix readState bs chunk stop p cap' ptr' next later fileBytes addr finish tail
      Ready Reply Pos Bound Step Sub IH].
  - intros Ptr Safe. split; [lia|]. split; [exact Ptr|].
    rewrite Write, (local_frame sp sp x _ _ Top ltac:(destruct Safe; lia)).
    apply (delivered_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ Stack Ready Reply Ptr).
    rewrite app_nil_r. exact Safe.
  - intros Ptr Safe.
    pose proof (stream_amount _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sub) as Length.
    assert (Short : OutsideInput b sp (prefix ++ chunk) x).
    { unfold OutsideInput in *. lia. }
    destruct (continue_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Stack Step Ptr Short) as [At Same].
    destruct (IH At Safe) as [_ [Result Last]].
    split; [rewrite amount_app in Length; pose proof (amount_nonneg chunk); lia|].
    split; [exact Result|]. rewrite Last, Same.
    exact (delivered_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ Stack Ready Reply Ptr Short).
Qed.

End X64MainStreamFrame.
Print Assumptions X64MainStreamFrame.stream_frame.
