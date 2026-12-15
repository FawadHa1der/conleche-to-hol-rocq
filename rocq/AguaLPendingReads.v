(** The two actual reads in each iteration come from the array returned
    by check_a. In particular scratch_enter cannot replace those records. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLProtectedArray
  AguaCheckerSourceProgram AguaLPendingPhaseB AguaLPendingRange AguaLPendingItem AguaLPendingDecode AguaLPendingPool.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLProtectedArray
  AguaLPendingPhaseB AguaLPendingRange AguaLPendingItem.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingReads.

Definition allowed name := negb (existsb (String.eqb name)
  ["check";"check_a";"install_decl_step";"install_fold_go";"install_fold_next";
   "install_step";"is_some";"pend_push"]).

Lemma array_safe : arrayProgramSafeb 137 allowed AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Definition records m := words m (tier0 137).
Lemma entry_records m count : records (heap (pendingState m count)) = records m.
Proof. unfold pendingState. destruct (X64Words.eqb (globals m 10) (W 0)); reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke U W add mul.
Lemma preserves name k args before values after :
  allowed name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args before = Ok (values,after) ->
  records (heap after) = records (heap before).
Proof.
  intros Selected Call.
  exact (call_array_preserved 137 allowed AguaCheckerSourceProgram k name args before values after
    (array_program_closed 137 allowed AguaCheckerSourceProgram array_safe) Selected Call
    (tier0 137) eq_refl).
Qed.

(** Offset zero is the value-group handle and offset two its visibility.
    Retain the invocation at the precise state where the two arguments
    are used. No decoding of the handle into a group is presumed. *)
Definition ReadAt m i :=
  exists group visibility k s values after,
    nth_error (records m) (3*i) = Some group /\
    nth_error (records m) (3*i+2) = Some visibility /\
    records (heap s) = records m /\
    AguaLPendingDecode.erecP (heap s) = AguaLPendingDecode.erecP m /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_value_group" [visibility;group] s = Ok (values,after).

Lemma observed m address v n :
  U address = Z.of_nat n ->
  ld64 m (tier0 137) address = Ok v ->
  nth_error (records m) n = Some v.
Proof.
  intros Index Read. unfold ld64 in Read.
  rewrite Index, getZ_nat in Read. unfold records.
  destruct (nth_error (words m (tier0 137)) n); [|discriminate].
  injection Read as Same. now rewrite Same.
Qed.

Lemma read_item m i tag final :
  Item (W (Z.of_nat i)) tag m final ->
  Z.of_nat i < 4611686018427387904 -> ReadAt m i.
Proof.
  intros (k & Guard & evs & entered & group & visibility & values & after &
    dvs & dropped & Enter & First & Third & Check & _ & _) Small.
  pose proof (preserves "scratch_enter" _ _ _ _ _ eq_refl Enter) as Frame.
  pose proof (AguaLPendingPool.pool _ _ _ _ _ _ AguaLPendingPool.enter Enter) as Pool.
  change (records (heap entered) = records m) in Frame.
  assert (Index : U (W (Z.of_nat i)) = Z.of_nat i).
  { rewrite U_W. apply Z.mod_small. unfold wordModulus. lia. }
  destruct (addresses _ Guard) as [Base Upper].
  pose proof (observed (heap entered) (mul (W 3) (W (Z.of_nat i))) group (3*i)%nat ltac:(rewrite Base, Index; lia) First) as Handle.
  pose proof (observed (heap entered) (add (mul (W 3) (W (Z.of_nat i))) (W 2)) visibility (3*i+2)%nat ltac:(rewrite Upper, Index; lia) Third) as Visible.
  rewrite Frame in Handle, Visible.
  exists group,visibility,k,(setLoc (setLoc (setLocs entered [4%nat] evs) 2 group) 3 visibility),
    values,after. exact (conj Handle (conj Visible (conj Frame (conj Pool Check)))).
Qed.

Lemma all_reads tag lo hi m final :
  Ordered tag lo hi m final ->
  records final = records m /\ AguaLPendingDecode.erecP final = AguaLPendingDecode.erecP m /\
  forall i, (lo <= i < hi)%nat -> ReadAt m i.
Proof.
  intro Order.
  induction Order as [index m|index limit initial fuel start returned middle last
    Before Small Heap Call Tail [Kept [Stable Read]]].
  - split; [reflexivity|]. split; [reflexivity|]. intros i Inside. lia.
  - pose proof (preserves "check_pending" _ _ _ _ _ eq_refl Call) as Frame.
    pose proof (AguaLPendingPool.pool _ _ _ _ _ _ AguaLPendingPool.check Call) as Pool.
    rewrite Heap in Frame, Pool. split; [exact (eq_trans Kept Frame)|].
    split; [exact (eq_trans Stable Pool)|].
    intros i Inside. destruct (Nat.eq_dec i index) as [Same|Later].
    + subst i. rewrite <- Heap. exact (read_item _ _ _ _ (proj2 (item _ _ _ _ _ _ Call)) Small).
    + specialize (Read i ltac:(lia)). unfold ReadAt in Read |- *. rewrite Frame, Pool in Read. exact Read.
Qed.

Theorem pending_reads m count final :
  PendingRun m count final ->
  records final = records m /\ AguaLPendingDecode.erecP final = AguaLPendingDecode.erecP m /\
  forall i, (i < Z.to_nat (U count))%nat -> ReadAt m i.
Proof.
  intros (k & tag & values & last & _ & _ & Call & Last). subst final.
  destruct (all_reads _ _ _ _ _ (proj2 (complete _ _ _ _ _ _ Call))) as [Kept [Stable Read]].
  rewrite entry_records in Kept. rewrite AguaLPendingPool.entry_pool in Stable.
  split; [exact Kept|]. split; [exact Stable|]. intros i Inside.
  specialize (Read i ltac:(lia)). unfold ReadAt in Read |- *. rewrite entry_records, AguaLPendingPool.entry_pool in Read. exact Read.
Qed.
End AguaLPendingReads.
Print Assumptions AguaLPendingReads.pending_reads.
