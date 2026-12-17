(** Establish the reverse loop invariant before the first
    quotient limb and preserve it across each successful back edge. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingSliceCopies AguaLPendingSliceDirect AguaCheckerSourceProgram AguaLPendingTempListScratchPosition
  AguaLPendingTempListScratchQuotient AguaLPendingPoolDivLoops AguaLPendingPoolDiv
  AguaLPendingSliceSingle AguaLRuntimeSequenceControl AguaCheckerSourcePart033.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingTempListScratchPosition AguaLPendingTempListScratchQuotient AguaLPendingPoolDivLoops AguaLRuntimeSequenceControl.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchDivide.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke set64.
Lemma group_run k a b c d tail s t :
  step P (exec P k) (Seq a (Seq b (Seq c (Seq d tail)))) s = Ok (Normal,t) ->
  step P (exec P k) (Seq (Seq (Seq (Seq a b) c) d) tail) s = Ok (Normal,t).
Proof. rewrite !runtime_sequence_associate. trivial. Qed.
Lemma sweep k s : Reverse s -> Scope k outer s.
Proof.
  intro Start. unfold outer. cbn [atSeq body AguaCheckerSourceFn1065].
  exists (fun _ => Reverse). split;[exact Start|]. split.
  - intros n u t Before Test Run.
    destruct (seq_normal _ _ _ _ _ Run) as (v & A & Rest).
    destruct (seq_normal _ _ _ _ _ Rest) as (w & B & Later).
    pose proof (group_run _ _ _ _ _ _ _ _ Later) as Work.
    pose proof (normal_seq _ _ _ _ _ _ B Work) as Tail.
    lazymatch type of A with
    | step _ _ ?a _ = _ =>
      lazymatch type of Work with
      | step _ _ (Seq ?b _) _ = _ =>
        exact (body_step n a b u t eq_refl eq_refl Before Test
          (normal_seq _ _ _ _ _ _ A Tail))
      end
    end.
  - intros n u Before Test. split;[exact I|]. intros v A. split;[exact I|]. intros w B.
    do 3 apply group_scope.
    lazymatch type of A with
    | step _ _ ?a _ = _ =>
      lazymatch goal with
      | |- Scope _ (Seq ?b _) _ =>
        exact (proj2 (proj2 (body_scope n a b u eq_refl eq_refl eq_refl eq_refl Before Test) v A) w B)
      end
    end.
Qed.
Definition prior := Seq zeroing (Assign 12 (Binary BAdd (Var 0) (Var 1))).
Lemma divide k s :
  locals s 4 = poolTop (heap s) ->
  locals s 15 = poolIndex (poolTop (heap s)) ->
  U (locals s 1) < 1099511627776 ->
  U (locals s 6) = U (locals s 4) + U (locals s 1) ->
  locals s 7 = W 0 ->
  Scope k AguaLPendingPoolDiv.divide s.
Proof.
  intros Top Base Max End Zero. unfold AguaLPendingPoolDiv.divide.
  apply group_scope. split;[apply quiet_scope;vm_compute;reflexivity|]. intros t Run.
  assert (Yes : protected [4%nat;15%nat;1%nat;6%nat;7%nat] prior = true) by reflexivity.
  destruct (transfer _ _ _ _ _ Yes Run) as [Loc [Cursor _]].
  split;[exact I|]. intros v AssignEnd. cbn [step evalE bind] in AssignEnd. injection AssignEnd as Eq. subst v.
  split;[apply sweep|intros;apply quiet_scope;reflexivity].
  change (locals t 4 = poolTop (heap t) /\
    locals t 15 = poolIndex (poolTop (heap t)) /\
    U (locals t 1) < 1099511627776 /\
    U (locals t 6) + U (locals t 7) = U (locals t 4) + U (locals t 1)).
  rewrite Cursor,(Loc 4%nat ltac:(cbn;auto)),(Loc 15%nat ltac:(cbn;auto)),
    (Loc 1%nat ltac:(cbn;auto)),(Loc 6%nat ltac:(cbn;auto 7)),
    (Loc 7%nat ltac:(cbn;auto 7)),Zero,zero_unsigned,Z.add_0_r.
  exact (conj Top (conj Base (conj Max End))).
Qed.
Local Ltac assign_step :=
  let t := fresh "mid" in let H := fresh "Set" in let Eq := fresh "Eq" in
  split;[exact I|];intros t H;cbn [step evalE bind] in H;injection H as Eq;subst t.
Local Ltac header :=
  split;[exact I|];intros u Read;rewrite (AguaLPendingSliceDirect.loaded _ 4 _ _ Read);
  assign_step;assign_step.
Lemma entry k s :
  Capacity (heap s) -> locals s 7 = W 0 -> Scope k (body AguaCheckerSourceFn1065) s.
Proof.
  intros Cap Zero. rewrite AguaLPendingPoolDiv.layout. unfold AguaLPendingPoolDiv.reserve.
  header. split;[apply quiet_scope;reflexivity|]. intros t Branch.
  rewrite (AguaLPendingSliceSingle.stopped_branch _ _ _ _ _ _ _ _ Branch).
  assign_step. apply guard. intro Test.
  change (Ok (U (free (heap s)) <? U (locals s 1)) = Ok false) in Test.
  injection Test as Room. apply Z.ltb_ge in Room.
  pose proof (pool_room_small _ _ _ (proj1 Cap) (fits _ _ Cap Room)) as Fit.
  apply guard. intros _. assign_step.
  apply divide;[reflexivity|reflexivity| |exact (pool_slice_add_unsigned _ _ Fit)|exact Zero].
  change (U (locals s 1) < 1099511627776).
  pose proof (pool_index_bound (poolTop (heap s))). lia.
Qed.
End AguaLPendingTempListScratchDivide.
