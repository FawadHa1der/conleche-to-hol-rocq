(** The pending array is a subsequence of the installation fold.
    Track the absolute queue slots even on suffixes with a nonempty
    prefix. The original visibility is the incoming fold accumulator. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaCheckerSourceProgram
  AguaLInstallFoldOrdered AguaLPendingDecode AguaLPendingOriginStep AguaLPendingReads.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLInstallFoldOrdered
  AguaLPendingDecode AguaLPendingOriginStep.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingOriginFold.

Local Opaque AguaCheckerSourceProgram W U invoke exec.

Definition Origin final j i g v :=
  Stored final j g (W (Z.of_nat i)) v /\
  exists k s values middle,
    pendCount (heap s) = j /\ pendCount (heap middle) = Datatypes.S j /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_decl_step" [W (Z.of_nat i);v] s = Ok (values,middle) /\
    Deferred k (W (Z.of_nat i)) v s values middle g.

Definition Later final j i :=
  forall q g r v, j < q < pendCount final ->
    Stored final q g r v -> (Z.of_nat i < U r)%Z.

Lemma unique_slot m j g i v g' i' v' :
  Stored m j g i v -> Stored m j g' i' v' -> g = g' /\ i = i' /\ v = v'.
Proof.
  intros (A & B & C) (D & E & F). split; [congruence|]. split; congruence.
Qed.

Theorem ordered lo hi acc m result final :
  Ordered AguaCheckerSourceProgram "install_decl_step" lo hi acc m result final ->
  (Z.of_nat hi < wordModulus)%Z ->
  pendCount m <= pendCount final /\
  lo + pendCount final <= hi + pendCount m /\
  Prefix m final /\
  forall j, pendCount m <= j < pendCount final ->
    exists i g v, lo <= i < hi /\ j + lo <= i + pendCount m /\
      i + pendCount final <= hi + j /\ Origin final j i g v /\ Later final j i.
Proof.
  intro Order. induction Order as [n a m|
    n limit a m fuel start values middle result last Less Begin Call Tail IH]; intro Small.
  - split; [lia|]. split; [lia|]. split.
    + intros j g i v _ Read. exact Read.
    + intros j Range. lia.
  - destruct (IH Small) as (Mono & Remaining & Frame & Rest).
    destruct (declaration _ _ _ _ _ _ Call) as [Keep Change].
    rewrite Begin in Keep, Change.
    assert (Step : pendCount m <= pendCount (heap middle) <= Datatypes.S (pendCount m)).
    { destruct Change as [Same|[Next _]]; lia. }
    split; [lia|]. split; [lia|]. split.
    + intros j g i v Old Read. apply Frame; [lia|]. exact (Keep j g i v Old Read).
    + intros j Range. destruct (Nat.lt_ge_cases j (pendCount (heap middle))) as [New|Old].
      * destruct Change as [Same|[Next (g & Read & Push)]]; [lia|].
        assert (Here : j = pendCount m) by lia. subst j.
        exists n,g,a. split; [lia|]. split; [lia|]. split; [lia|]. split.
        -- split; [apply Frame; [lia|exact Read]|].
           exists fuel,start,values,middle. rewrite Begin. exact (conj eq_refl (conj Next (conj Call Push))).
        -- intros q g' r v Bounds Found.
           destruct (Rest q ltac:(lia)) as (i & h & w & Inside & _ & _ & [Observed _] & _).
           destruct (unique_slot _ _ _ _ _ _ _ _ Found Observed) as [_ [Eq _]].
           rewrite Eq, word_constant_value by lia. lia.
      * destruct (Rest j ltac:(lia)) as (i & g & v & Inside & Rank & Space & Trace & After).
        exists i,g,v. split; [lia|]. split; [lia|]. split; [lia|]. exact (conj Trace After).
Qed.

Definition OrderedSlots final len :=
  pendCount final <= len /\
  forall j, j < pendCount final ->
    exists i g v, j <= i < len /\ i + pendCount final <= len + j /\
      Origin final j i g v /\ Later final j i.

Theorem from_empty len m result final :
  Ordered AguaCheckerSourceProgram "install_decl_step" 0 len (W 0) m result final ->
  (Z.of_nat len < wordModulus)%Z -> pendCount m = 0 -> OrderedSlots final len.
Proof.
  intros Trace Small Zero.
  destruct (ordered _ _ _ _ _ _ Trace Small) as (_ & Count & _ & All).
  split; [lia|]. intros j InRange.
  destruct (All j ltac:(lia)) as (i & g & v & Inside & Rank & Space & OriginAt & After).
  exists i,g,v. split; [lia|]. exact (conj Space (conj OriginAt After)).
Qed.

Lemma same_slots m t len :
  Same m t -> OrderedSlots m len -> OrderedSlots t len.
Proof.
  intros [Count Array] [Size All].
  split; [rewrite Count; exact Size|].
  intros j Inside. rewrite Count in Inside.
  destruct (All j Inside) as (i & g & v & Rank & Room & [StoredAt Trace] & After).
  exists i,g,v. split; [exact Rank|]. split; [rewrite Count; exact Room|].
  split.
  - split; [unfold Stored; rewrite Array; exact StoredAt|exact Trace].
  - intros q h r w Bounds Read. rewrite Count in Bounds.
    unfold Stored in Read. rewrite Array in Read. exact (After _ _ _ _ Bounds Read).
Qed.

End AguaLPendingOriginFold.
Print Assumptions AguaLPendingOriginFold.from_empty.
