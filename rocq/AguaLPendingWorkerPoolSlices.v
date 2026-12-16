(** The remaining read effects require only the three kinds of live
    data backed by pool slices. The old offsets and lengths are retained
    for every row of each tier. A prefix argument is sufficient, but
    unrelated pool words need not be preserved. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaPairFields AguaLArenaStoreReadFrame
  AguaLArenaPool AguaLArenaPoolReadback AguaLArenaPoolPrefix
  AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded AguaLArenaUniverseListPoolBounded
  AguaLArenaExprPhysical AguaLArenaUniverseListPhysical
  AguaLPendingLqPath AguaLPendingWorkerGraphCode AguaLPendingWorkerReadback
  AguaLPendingWorkerPushRows
  AguaCheckerSourceProgram AguaLPendingWorkerPushViews
  AguaLPendingWorkerPoolFrame AguaLPendingWorkerPoolRows
  AguaLPendingWorkerGraphEffects AguaLPendingWorkerLeafEffects AguaLPendingWorkerInterns.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaPairFields AguaLArenaStoreReadFrame
  AguaLArenaPool AguaLArenaPoolReadback AguaLArenaPoolPrefix
  AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded AguaLArenaUniverseListPoolBounded
  AguaLArenaExprPhysical AguaLArenaUniverseListPhysical
  AguaLPendingLqPath AguaLPendingWorkerGraphCode AguaLPendingWorkerReadback
  AguaLPendingWorkerPushRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerPoolSlices.
Local Notation P := AguaCheckerSourceProgram.

Module Pool := AguaLPendingWorkerPoolFrame.
Module Rows := AguaLPendingWorkerPoolRows.
Module Views := AguaLPendingWorkerPushViews.
Module E := AguaLPendingWorkerLeafEffects.
Module G := AguaLPendingWorkerGraphEffects.
Module I := AguaLPendingWorkerInterns.

Definition Slice m t c j k := forall u i, U u < 2 -> U i < n c m u ->
  let offset := field (constructorSchema c) m u i (W j) in
  let len := field (constructorSchema c) m u i (W k) in
  poolWords t offset len = poolWords m offset len.
Definition Slices m t := Slice m t CStr 1 2 /\ Slice m t CLevels 0 1 /\ Slice m t CLit 1 2.

Theorem prefix m t :
  NamePoolBounded m -> UniverseListPoolBounded m -> LiteralPoolBounded m ->
  PoolPrefixAgree m t (poolTop m) -> Slices m t.
Proof.
  intros Names Lists Lits Agree. split; [|split]; intros u i Tier Live;
    apply (pool_words_prefix m t _ _ _ Agree).
  - exact (Names u i Tier Live).
  - exact (Lists u i Tier Live).
  - exact (Lits u i Tier Live).
Qed.

Lemma literal_words m offset len :
  poolWords m offset len = exprPoolWords m offset len.
Proof.
  unfold poolWords,exprPoolWords. change (W 0) with (W (Z.of_nat 0)).
  rewrite pool_words_sequence. reflexivity.
Qed.

Local Opaque AguaCheckerSourceProgram exec invoke W U add.
Lemma names m t : Slice m t CStr 1 2 -> Pool.StringsStable m t.
Proof.
  intros Same u i Tier Live. rewrite !name_pool_bytes_words.
  now rewrite (Same u i Tier Live).
Qed.
Lemma lists m t :
  All m t -> Slice m t CLevels 0 1 -> Views.Lists m t.
Proof.
  intros AllRows Same u i Tier Live.
  pose proof (proj2 (AllRows CLevels u Tier) i Live) as Old.
  unfold R.Old in Old. unfold universeListRecord.
  repeat rewrite Old by reflexivity. exact (Same u i Tier Live).
Qed.
Lemma expressions m t :
  All m t -> Slice m t CLit 1 2 -> Views.Fields m t.
Proof.
  intros AllRows Same c u i Tier Live.
  pose proof (proj2 (AllRows c u Tier) i Live) as Old.
  unfold R.Old in Old.
  destruct c; cbn [exprRecordFields];try reflexivity;
    unfold packedFieldLow,packedFieldHigh;
    repeat rewrite Old by reflexivity;try reflexivity.
  unfold physicalExprLiteral. repeat rewrite Old by reflexivity.
  rewrite <- !literal_words. rewrite !name_pool_bytes_words,(Same u i Tier Live). reflexivity.
Qed.

Theorem preserved k f args s vs t :
  pool f = true -> invoke P (exec P k) f args s = Ok (vs,t) ->
  Slices (heap s) (heap t) -> Pool.PoolReads (heap s) (heap t).
Proof.
  intros Allowed Run [Str [Us Lits]].
  destruct (Rows.rows _ _ _ _ _ _ Allowed Run) as [AllRows Tags].
  pose proof (proj1 (Pool.frame _ _ _ _ _ _ Allowed Run) CStr eq_refl) as Frame.
  pose proof (read_frame_open _ _ _ Frame) as Open.
  split; [exact (names _ _ Str)|]. split.
  - exact (Views.lists _ _ Open AllRows (lists _ _ AllRows Us)).
  - split; [exact Tags|].
    exact (Views.expr _ _ Open AllRows (expressions _ _ AllRows Lits)).
Qed.

Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).

Definition Live :=
  forall owner k outputs f args s values replies t,
    pool f = true ->
    site owner (Datatypes.S k) (Call outputs f args) s ->
    evalArgs args s = Ok values ->
    invoke P (exec P k) f values s = Ok (replies,t) ->
    Slices (heap s) (heap t).

Theorem pools : Live -> E.Pools root fuel actual initial.
Proof.
  intros Support owner k outputs f args s values replies t Allowed Path Args Run.
  exact (preserved _ _ _ _ _ _ Allowed Run (Support _ _ _ _ _ _ _ _ _ Allowed Path Args Run)).
Qed.
Theorem required base :
  I.Children root fuel actual initial -> Live ->
  G.Misses root fuel actual initial base ->
  G.Required root fuel actual initial base.
Proof.
  intros Child PoolLive Miss.
  exact (I.required root fuel actual initial base Child (pools PoolLive) Miss).
Qed.
End Root.
End AguaLPendingWorkerPoolSlices.
