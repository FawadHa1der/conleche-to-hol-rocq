(** Recover a guarded list-row witness from successful ls_node.
    A later physical list table supplies the width of its saved slice. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolReadback AguaLArenaUniverseListPhysical AguaLFrontIdGet
  AguaLReadOnlyCalls AguaLPendingExprRows AguaLPendingTempHandles AguaLPendingTempLookup
  AguaLPendingTempListRead AguaLPendingTempReplacementRows
  AguaCheckerSourcePart029 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolReadback AguaLArenaUniverseListPhysical AguaLFrontIdGet
  AguaLReadOnlyCalls AguaLPendingTempHandles AguaLPendingTempListRead AguaLPendingTempReplacementRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempReplacementRead.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add mul ld64 exec invoke.

Lemma recover m base n : Lists m -> Saved m base n -> AguaLPendingTempLookup.Span m base n.
Proof.
  intros Rows (u & i & Small & Open & Live & Off & Len).
  pose proof (Rows _ _ Small Open Live) as All.
  unfold universeListRecord in All. rewrite Off,Len in All. exact (vector _ _ _ All).
Qed.
Lemma row m h i :
  evalC (AguaLPendingExprRows.Closed 0) (State m (localsInit [AguaLPendingExprRows.Tier h])) = Ok false ->
  evalC test (State m (localsInit [h;AguaLPendingExprRows.Tier h;i])) = Ok false ->
  Saved m (readWord m (tierA 39 (AguaLPendingExprRows.Tier h)) (ra i))
    (readWord m (tierA 39 (AguaLPendingExprRows.Tier h)) (add (ra i) (W 1))).
Proof.
  intros Open Count.
  cbn [test evalC evalCmp evalE evalBin bind locals localsInit nth heap] in Count.
  destruct (ld64 m (tier0 1) (add (W 40) (AguaLPendingExprRows.Tier h))) as [n|err] eqn:Size;
    cbn [bind] in Count;[|discriminate].
  injection Count as Bound.
  assert (Below : U i < U (count (constructorSchema CLevels) m (AguaLPendingExprRows.Tier h))).
  { change (U i < U (readWord m (tier0 1) (add (W 40) (AguaLPendingExprRows.Tier h)))).
    rewrite (front_id_ld64 _ _ _ _ Size). exact (proj1 (Z.leb_gt _ _) Bound). }
  exists (AguaLPendingExprRows.Tier h),i. split; [exact (AguaLPendingExprRows.small h)|].
  split; [exact (AguaLPendingExprRows.active _ _ Open)|]. split; [exact Below|].
  unfold field,address. rewrite add_zero. split;reflexivity.
Qed.
Theorem read k s h vs t :
  invoke P (exec P k) "ls_node" [h] s = Ok (vs,t) ->
  t = s /\ Saved (heap s) (hd (W 0) vs) (hd (W 0) (tl vs)).
Proof.
  intro Run. split.
  { exact (read_only_call _ P k "ls_node" [h] s vs t closed eq_refl Run). }
  destruct (@invoke_body _ _ _ _ _ _ _ _ code Run) as (r & u & Body & Values & _).
  subst vs. destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn0957] in Body.
  destruct (AguaLPendingExprRows.guard _ _ _ _ _ _ Body) as [_ A].
  destruct (AguaLPendingExprRows.assign _ _ _ _ _ _ _ A) as (v & Tier & B).
  change (Ok (AguaLPendingExprRows.Tier h) = Ok v) in Tier. injection Tier as Eq. subst v.
  destruct (AguaLPendingExprRows.assign _ _ _ _ _ _ _ B) as (i & _ & C).
  destruct (AguaLPendingExprRows.guard _ _ _ _ _ _ C) as [Open D].
  destruct (AguaLPendingExprRows.guard _ _ _ _ _ _ D) as [Count Return].
  rewrite (returned _ _ _ _ Return). exact (row (heap s) h i Open Count).
Qed.
End AguaLPendingTempReplacementRead.
Print Assumptions AguaLPendingTempReplacementRead.read.
