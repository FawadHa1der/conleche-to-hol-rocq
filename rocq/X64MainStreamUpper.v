(** The six callee-saved words and the return word above them
    survive all streamed reads and reallocations. The read services
    may change payload bytes below the call slot. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes X64ExecutionBound
  X64ELFMapping X64OutputSteps X64MainReadNop X64MainReadBytes X64MainReadLoop
  X64MainReadWitness X64MainGrowCall X64MainGrowNext X64MainGrowLoop X64MainGrowWitness
  X64MainJointFrame X64MainStreamFrame AguaLPhysicalLayout AguaLPhysicalMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes X64ExecutionBound
  X64ELFMapping X64OutputSteps X64MainReadNop X64MainReadBytes X64MainReadLoop
  X64MainReadWitness X64MainGrowCall X64MainGrowNext X64MainGrowLoop X64MainGrowWitness
  X64MainJointFrame X64MainStreamFrame AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainStreamUpper.

Definition Upper sp x := (sp+336 <= x < sp+392)%nat.
Definition StackTop sp := Z.of_nat (sp+392) < wordModulus.

Local Opaque W U load store readExecute.

Lemma upper_store sp y x m v :
  StackTop sp -> Upper sp x -> (y <= sp+240)%nat ->
  store 8 m (address y) v (address x) = m (address x).
Proof.
  unfold StackTop,Upper. intros Top Range Below. apply store_outside.
  intros j J. rewrite address_offset. intro Eq. apply (f_equal U) in Eq.
  rewrite !address_value in Eq by lia. lia.
Qed.

Lemma upper_ensure sp y x m :
  StackTop sp -> Upper sp x -> (y <= sp+240)%nat ->
  ensure m y (address x) = m (address x).
Proof.
  intros Top Range Below. unfold ensure. destruct (load 8 m (address y)); [reflexivity|].
  exact (upper_store sp y x _ _ Top Range Below).
Qed.

Lemma upper_delivery f b sp jobs desc cap ptr xs sent bytes ys stop p x :
  StackTop sp -> Upper sp x ->
  X64MainGrowNext.Cursor f b sp jobs desc cap ptr xs sent ->
  Delivered (sample b bytes) b sp ptr xs ys sent stop p ->
  dmem stop (address x) = dmem sent (address x).
Proof.
  unfold StackTop,Upper.
  intros Top Range (Req & _ & Room & Short) [(_ & _ & Size & Event) _].
  pose proof (f_equal machine Event) as E.
  change (stop = filled sent ys) in E. subst stop.
  change (inject (dmem sent) (regs sent RSI) ys (address x) = dmem sent (address x)).
  change (amount ys <= U (regs sent RDX)) in Size.
  destruct (request_bounds _ _ _ _ _ _ _ _ _ Req Short) as [Dest Len].
  unfold Below in Room. pose proof (U_range ptr).
  apply outside. right. rewrite address_value by lia. rewrite Dest. unfold offset.
  unfold amount in *. rewrite U_W, Z.mod_small by lia. lia.
Qed.

Lemma upper_continue f b sp mode desc cap ptr zs stop p bits cap' ptr' next later x :
  StackTop sp -> Upper sp x -> 0 <= b -> 2642696+b <= U ptr -> Below sp ptr cap ->
  Continue (resizeSample b) f b sp mode desc cap ptr zs stop p bits cap' ptr' next later ->
  dmem next (address x) = dmem stop (address x).
Proof.
  intros Top Range Low Bottom Space Step.
  destruct Step as [n Gap Run Write|req reply q n Exact Run Args Push Event Frame OK Back Store].
  - rewrite Write. exact (upper_store sp sp x _ _ Top Range ltac:(lia)).
  - destruct Event as [_ [prefix [Size [_ [_ EventEq]]]]].
    pose proof (f_equal machine EventEq) as E.
    change (reply = rehome b req prefix) in E. subst reply.
    destruct Args as (_ & _ & _ & Count & _).
    change (amount prefix = U (regs req R14)) in Size. rewrite Count in Size.
    rewrite Store, (upper_store sp sp x _ _ Top Range ltac:(lia)).
    change (inject (dmem req) (arena b) prefix (address x) = dmem stop (address x)).
    rewrite outside.
    + rewrite Push. exact (upper_store sp sp x _ _ Top Range ltac:(lia)).
    + right. unfold StackTop in Top. unfold Upper in Range. unfold Below in Space.
      pose proof (U_range ptr). rewrite address_value by lia. unfold arena. rewrite U_W, Z.mod_small by lia. lia.
Qed.

Theorem stream_upper f b sp jobs desc bytes cap ptr xs sent bits input result out rest x :
  StackTop sp -> Upper sp x -> 0 <= b ->
  Stream (sample b bytes) (resizeSample b) f b sp jobs desc cap ptr xs sent bits input result out rest ->
  dmem out (address x) = dmem sent (address x).
Proof.
  intros Top Range Low Trace.
  induction Trace as
    [c a prefix readState bs reply q finish Ready Reply Run Write
    |c a prefix readState bs chunk stop p cap' ptr' next later fileBytes addr finish tail
      Ready Reply Pos Bound Step Sub IH].
  - rewrite Write, (upper_store sp sp x _ _ Top Range ltac:(lia)).
    exact (upper_delivery _ _ _ _ _ _ _ _ _ _ _ _ _ _ Top Range Ready Reply).
  - pose proof (upper_delivery _ _ _ _ _ _ _ _ _ _ _ _ _ _ Top Range Ready Reply) as First.
    destruct Ready as (_ & Base & Space & _).
    rewrite IH, (upper_continue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Top Range Low Base Space Step).
    exact First.
Qed.

End X64MainStreamUpper.
Print Assumptions X64MainStreamUpper.stream_upper.
