(** The actual installation accumulator counts installed slots. A
    deferred entry stores the incoming count, before its own increment.
    Exceptional immediate branches need a width proof only at the
    incoming rank for their own declaration. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourceInstallSkel X64Words AguaL AguaLArenaHandleBitOps
  AguaCheckerSourceProgram AguaLInstallFoldOrdered AguaLPendingDecode
  AguaLPendingOriginStep AguaLPendingOriginFold AguaLPendingPinFrame AguaLPendingInstallFrame AguaLPendingChoice
  AguaLPendingSourceRank AguaLPendingMachineStep.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLInstallFoldOrdered
  AguaLPendingDecode AguaLPendingOriginStep AguaLPendingOriginFold AguaLPendingPinFrame
  AguaLPendingInstallFrame AguaLPendingChoice AguaLPendingSourceRank AguaLPendingMachineStep.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingRankFold.

Local Opaque AguaCheckerSourceProgram exec invoke U W rank pendCount.

Definition AtRank ds m :=
  forall j, j < pendCount m ->
    exists g index v, Stored m j g index v /\
      U v = Z.of_nat (rank ds (Z.to_nat (U index))).

Definition Widths base ds :=
  forall i d v, nth_error ds i = Some d ->
    ContextAt base i d -> U v = Z.of_nat (rank ds i) ->
    Exceptional base i d v.

Lemma transport ds m t :
  Same m t -> AtRank ds m -> AtRank ds t.
Proof.
  intros [Count Array] All j Inside.
  rewrite Count in Inside. destruct (All j Inside) as (g & index & v & Read & Rank).
  exists g,index,v. split; [|exact Rank]. unfold Stored. rewrite Array. exact Read.
Qed.

Lemma append ds i v m t witness :
  (Z.of_nat i < wordModulus)%Z -> U v = Z.of_nat (rank ds i) ->
  Effect m t (W (Z.of_nat i)) v witness -> AtRank ds m ->
  AtRank ds t.
Proof.
  intros Fits View [Keep Change] Old j Inside.
  destruct (Nat.lt_ge_cases j (pendCount m)) as [Before|After].
  - destruct (Old j Before) as (g & p & x & Read & Rank).
    exists g,p,x. exact (conj (Keep _ _ _ _ Before Read) Rank).
  - destruct Change as [Count|[Count (group & New & _)]]; [lia|].
    assert (Here : j = pendCount m) by lia. subst j.
    exists group,(W (Z.of_nat i)),v. split; [exact New|].
    rewrite word_constant_value, Nat2Z.id by lia. exact View.
Qed.

Theorem fold base ds lo hi a m result final :
  Ordered AguaCheckerSourceProgram "install_decl_step" lo hi a m result final ->
  hi = List.length ds -> (Z.of_nat hi < wordModulus)%Z ->
  (forall i d, nth_error ds i = Some d -> ContextAt base i d) ->
  Widths base ds ->
  Live base m -> AtRank ds m -> U a = Z.of_nat (rank ds lo) ->
  AtRank ds final /\ U result = Z.of_nat (rank ds hi).
Proof.
  intro Run.
  induction Run as [i x h|
    i limit x h fuel start returned middle answer last Less Begin Call Tail IH];
    intros Size Bound Source Other Kept Old View.
  - exact (conj Old View).
  - destruct (nth_error ds i) as [d|] eqn:At.
    + pose proof (Source _ _ At) as RowAt.
      rewrite <- Begin in Kept, Old.
      pose proof (increment _ _ _ _ _ _ _ _ RowAt Kept (Other i d x At RowAt View) Call)
        as Increase.
      apply (IH Size Bound Source Other).
      * exact (AguaLPendingInstallFrame.keep "install_decl_step" _ _ _ _ _ base eq_refl eq_refl Call Kept).
      * exact (append ds i x (heap start) (heap middle) _ ltac:(lia) View (declaration _ _ _ _ _ _ Call) Old).
      * rewrite (rank_step ds i d At), Nat2Z.inj_add, Increase, View. reflexivity.
    + apply nth_error_None in At. lia.
Qed.

Lemma decoded ds m queue :
  AtRank ds m -> PendR m queue ->
  Forall (fun pc => vis pc = rank ds (pos pc)) queue.
Proof.
  intros All [Count Reads _]. apply Forall_forall. intros pc Member.
  destruct (@In_nth_error _ _ _ Member) as [j Here].
  assert (Inside : j < List.length queue).
  { apply nth_error_Some. rewrite Here. discriminate. }
  destruct (All j ltac:(lia)) as (g & p & v & Entry & V).
  pose proof (Reads j Inside) as Dec. rewrite (nth_error_nth _ _ defaultPending Here) in Dec.
  destruct (proj1 (decPend_spec _ _ _) Dec)
    as (h & q & w & A & B & C & _ & Position & Visibility).
  destruct (unique_slot m j g p v h q w Entry (conj A (conj B C))) as [_ [Index Value]].
  rewrite <- Visibility, <- Value, V, Nat2Z.id, Index, Position. reflexivity.
Qed.
End AguaLPendingRankFold.
Print Assumptions AguaLPendingRankFold.fold AguaLPendingRankFold.decoded.
