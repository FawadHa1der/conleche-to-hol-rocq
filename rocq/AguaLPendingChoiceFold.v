(** Relate the physical PEND suffix to exactly the source-selected
    positions. The slot number and declaration number advance separately.
    No identity of the two queues or lower bound on their length is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaCheckerSourceProgram
  AguaLInstallFoldOrdered AguaLPendingDecode AguaLPendingOriginStep
  AguaLPendingPinFrame AguaLPendingSourceOrder AguaLPendingChoice AguaLPendingChoiceStep.
Import ListNotations X64Words AguaL AguaLInstallFoldOrdered AguaLPendingDecode
  AguaLPendingOriginStep AguaLPendingPinFrame AguaLPendingSourceOrder AguaLPendingChoice.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingChoiceFold.

Local Opaque AguaCheckerSourceProgram exec invoke W U pendCount.

Definition Slots m first (xs : list nat) :=
  pendCount m = first + List.length xs /\
  forall j i, nth_error xs j = Some i ->
    exists g v, Stored m (first+j) g (W (Z.of_nat i)) v.

Lemma prepend m first i tail g v :
  Stored m first g (W (Z.of_nat i)) v ->
  Slots m (Datatypes.S first) tail -> Slots m first (i::tail).
Proof.
  intros Entry [Count Reads]. split; [cbn [List.length]; lia|].
  intros [|j] p Here.
  - cbn [nth_error] in Here. injection Here as Same. subst p.
    rewrite Nat.add_0_r. exists g,v. exact Entry.
  - rewrite Nat.add_succ_r. exact (Reads j p Here).
Qed.

Definition Rows base lo (ds : list Declaration) :=
  forall j d, nth_error ds j = Some d -> ContextAt base (lo+j) d.

Theorem slots base lo hi a m result final :
  Ordered AguaCheckerSourceProgram "install_decl_step" lo hi a m result final ->
  Frame base m ->
  forall ds, hi = lo + List.length ds -> Rows base lo ds ->
    Prefix m final /\ Slots final (pendCount m) (indices lo ds).
Proof.
  intro Run.
  induction Run as [i a m|
    i limit a m fuel start returned middle result last Less Begin Call Tail IH];
    intros Current [|d ds] Size Source.
  - split.
    + intros j g p v _ Here. exact Here.
    + split; [cbn [indices List.length]; lia|]. intros [] p; discriminate.
  - cbn [List.length] in Size. lia.
  - cbn [List.length] in Size. lia.
  - cbn [List.length] in Size.
    assert (At : ContextAt base i d).
    { pose proof (Source 0 d eq_refl) as Head. now rewrite Nat.add_0_r in Head. }
    assert (Rest : Rows base (Datatypes.S i) ds).
    { intros j item Here. rewrite Nat.add_succ_l, <- Nat.add_succ_r.
      exact (Source (Datatypes.S j) item Here). }
    rewrite <- Begin in Current.
    destruct (AguaLPendingChoiceStep.effect _ _ _ _ _ _ _ _ At Current Call)
      as (Next & Keep & Action).
    rewrite Begin in Keep, Action.
    destruct (IH Next ds ltac:(lia) Rest) as [Suffix Out].
    assert (Bound : pendCount m <= pendCount (heap middle)).
    { destruct (eligible d); [destruct Action as [New _]|]; lia. }
    split.
    + intros j g p v Old Read. apply Suffix; [lia|exact (Keep _ _ _ _ Old Read)].
    + cbn [indices]. destruct (eligible d).
      * destruct Action as (New & g & StoredAt). rewrite New in Out.
        apply (prepend _ _ _ _ g a); [apply Suffix; [lia|exact StoredAt]|exact Out].
      * rewrite Action in Out. exact Out.
Qed.

End AguaLPendingChoiceFold.
Print Assumptions AguaLPendingChoiceFold.slots.
