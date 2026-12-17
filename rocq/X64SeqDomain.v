(** A successful numeric trace cannot create a mapping. The interpreter
    tests every byte before any store, and choose has no successful branch
    for external memory. A return to an initially unmapped PC therefore
    cannot be followed by another instruction on that stream. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64Ownership
  X64SetupStoreBytes X64NumericDecode X64ExecutionBound X64NumericExecution
  X64ActualOwnership X64DriverNumericOrder.
Import ListNotations X64Words X64 X64Memory X64MemoryOwnership X64Ownership
  X64SetupStoreBytes X64NumericDecode X64ExecutionBound X64NumericExecution
  X64ActualOwnership X64DriverNumericOrder.
Open Scope Z_scope.
Set Implicit Arguments.
Module X64SeqDomain.

(** This is the reverse of store_ownership, with the actual load guard.
    The footprint argument does not require distinct addresses or a bound
    on n, and remains valid across address wraparound. *)
Lemma checked_store n m a old v :
  load n m a = Some old -> PreservesOwnership (store n m a v) m.
Proof.
  intros Read q [b Byte].
  destruct (m q) as [c|] eqn:Before.
  - exists c. exact Before.
  - assert (Outside : forall j, (j < n)%nat -> q <> offset a j).
    { intros j J Same.
      destruct (proj1 (@load_owned n m a) (ex_intro _ old Read) j J) as [c Cell].
      rewrite <- Same, Before in Cell. discriminate. }
    rewrite (@store_outside n m a v q Outside), Before in Byte. discriminate.
Qed.

Lemma write_memory A n d a v (k : data -> effect A) Q :
  (forall t, Keeps t d -> WeakAll Q (k t)) -> WeakAll Q (writeMem n d a v k).
Proof.
  intro H. unfold writeMem. destruct (load n (dmem d) a) eqn:Read;
    cbn [WeakAll]; [|exact I].
  apply H. exact (@checked_store n (dmem d) a _ (U v) Read).
Qed.

Lemma write_operand A n d a v (k : data -> effect A) Q :
  (forall t, Keeps t d -> WeakAll Q (k t)) -> WeakAll Q (writeRM n d a v k).
Proof.
  intro H. destruct a; cbn [writeRM].
  - apply H. apply ownership_refl.
  - apply write_memory, H.
Qed.

(** Use the same read-only continuations as interp_keeps. For every
    writing instruction the new premise points from output to input. *)
Lemma interp_domain A ls pc i d (next : data -> effect A) jump Q :
  (forall t, Keeps t d -> WeakAll Q (next t)) ->
  (forall a t, Keeps t d -> WeakAll Q (jump a t)) ->
  WeakAll Q (interp ls pc i d next jump).
Proof.
  intros N J. destruct i; cbn [interp].
  - apply weak_readOp. intro v. apply write_operand. intros t T. apply N, T.
  - apply weak_readRM. intro v. apply write_operand. intros t T. apply N, T.
  - apply weak_readMem. intro v. apply N, ownership_refl.
  - apply N, ownership_refl.
  - destruct b; cbn [interp];
      repeat (first [apply weak_readOp; intro | apply weak_readRM; intro]);
      try (cbn [WeakAll]; intro);
      apply write_operand; intros t T; apply N, T.
  - apply weak_readRM. intro a. apply weak_readOp. intro b. apply N, ownership_refl.
  - apply weak_readRM. intro a. apply weak_readOp. intro b. cbn [undefinedProduct WeakAll].
    intros sf zf af pf. apply N, ownership_refl.
  - apply weak_readRM. intro b. cbn [undefinedProduct WeakAll].
    intros sf zf af pf. apply N, ownership_refl.
  - apply weak_readRM. intro a. destruct (Z.eqb (shiftCount d c) 0).
    + apply write_operand. intros t T. apply N, T.
    + cbn [WeakAll]. intro af. destruct (Z.eqb (shiftCount d c) 1).
      * apply write_operand. intros t T. apply N, T.
      * cbn [WeakAll]. intro ofl. apply write_operand. intros t T. apply N, T.
  - apply weak_readRM. intro v. apply N, ownership_refl.
  - apply weak_readOp. intro v. apply write_memory. intros t T. apply N, T.
  - apply weak_readMem. intro v. apply write_operand. intros t T. apply N, T.
  - apply J, ownership_refl.
  - destruct (test c (status d)); [apply J|apply N]; apply ownership_refl.
  - apply write_memory. intros t T. apply J, T.
  - apply weak_readMem. intro v. apply J, ownership_refl.
  - apply weak_readRM. intro v. apply write_memory. intros t T. apply N, T.
Qed.

Unset Implicit Arguments.
Lemma numeric_domain s :
  WeakAll (fun t => Keeps (machine t) (machine s)) (numericExecute s).
Proof.
  unfold numericExecute.
  destruct (numericDecode (pc s) (currentBytes (dmem (machine s)) (pc s) 15))
    as [[op width]|]; [|exact I].
  cbn [WeakAll]. apply interp_domain; cbn [WeakAll machine]; auto.
Qed.

Lemma drive_domain n : forall s bits t tail,
  drive numericExecute n s bits = Some (t,tail) ->
  Keeps (machine t) (machine s).
Proof.
  induction n as [|n IH]; intros s bits t tail Run.
  - cbn [drive] in Run. injection Run as Same _. subst t. apply keeps_refl.
  - cbn [drive] in Run.
    destruct (choose (numericExecute s) bits) as [[u rest]|] eqn:Step; [|discriminate].
    exact (@keeps_trans (machine t) (machine u) (machine s)
      (IH u rest t tail Run) (chosen_weak _ _ (numeric_domain s) bits u rest Step)).
Qed.

Theorem drive_absent n s bits t tail q :
  drive numericExecute n s bits = Some (t,tail) ->
  dmem (machine s) q = None -> dmem (machine t) q = None.
Proof.
  intros Run Empty. destruct (dmem (machine t) q) as [b|] eqn:Byte; [|reflexivity].
  pose proof (drive_domain n s bits t tail Run) as Back.
  destruct (Back q (ex_intro _ b Byte)) as [v Cell]. rewrite Empty in Cell. discriminate.
Qed.

Theorem drive_stuck k t tail :
  dmem (machine t) (pc t) = None ->
  drive numericExecute (Datatypes.S k) t tail = None.
Proof.
  intro Empty.
  assert (Window : currentBytes (dmem (machine t)) (pc t) 15 = []).
  { cbn [currentBytes]. rewrite Empty. reflexivity. }
  assert (InvalidTick : numericExecute t = Invalid).
  { unfold numericExecute. rewrite Window. reflexivity. }
  cbn [drive]. rewrite InvalidTick. reflexivity.
Qed.

Local Opaque drive numericExecute.
Theorem unique_return n m s bits t tail u more :
  drive numericExecute n s bits = Some (t,tail) ->
  drive numericExecute m s bits = Some (u,more) ->
  pc t = pc u -> dmem (machine s) (pc t) = None ->
  n = m /\ t = u /\ tail = more.
Proof.
  intros First Second Equal Empty.
  destruct (order_two s bits n t tail m u more First Second)
    as [[_ [k [_ Later]]]|[Same|[_ [k [_ Later]]]]].
  - rewrite (drive_stuck k t tail (drive_absent n s bits t tail (pc t) First Empty))
      in Later. discriminate.
  - exact Same.
  - rewrite Equal in Empty.
    rewrite (drive_stuck k u more (drive_absent m s bits u more (pc u) Second Empty))
      in Later. discriminate.
Qed.
End X64SeqDomain.
