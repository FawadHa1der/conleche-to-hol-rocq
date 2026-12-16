(** Reconstruct physical expression rows after a successful push and
    transport all previous wide and narrow expression views. The new key
    comes from the actual stored fields, so no external size hypothesis is
    needed even when the source packs its inputs into 32-bit halves. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLArenaHandle AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
  AguaLArenaNameStores AguaLArenaNameGraphExtension AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical
  AguaLArenaLevelMetadataPreservation AguaLArenaNameLevelInvariant
  AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprReadFrame
  AguaLArenaExprBvarExtension AguaLArenaPoolReadback
  AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLPendingPinRecord AguaLPendingPinWrites AguaLArenaTable
  AguaLArenaExprPhysical AguaLArenaPairFields AguaLPendingPinUnchanged
  AguaLArenaSlots AguaLArenaLiteralPoolBounded AguaLArenaUniverseListPoolBounded AguaLPendingPinRows
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLArenaHandle AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
  AguaLArenaNameStores AguaLArenaNameGraphExtension AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical
  AguaLArenaLevelMetadataPreservation AguaLArenaNameLevelInvariant
  AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaExprReadFrame
  AguaLArenaExprBvarExtension AguaLArenaPoolReadback
  AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLPendingPinRecord AguaLPendingPinWrites AguaLArenaTable
  AguaLArenaExprPhysical AguaLArenaPairFields AguaLPendingPinUnchanged
  AguaLArenaSlots AguaLArenaLiteralPoolBounded AguaLArenaUniverseListPoolBounded AguaLPendingPinRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinExpression.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque W U add.
Definition Extended before after :=
  NodesExtend _ (handle ExprKind) word (bvarRows before) (bvarRows after) /\
  NodesExtend _ (handle ExprKind) word (fvarRows before) (fvarRows after) /\
  NodesExtend _ (handle ExprKind) word (sortRows before) (sortRows after) /\
  NodesExtend _ (handle ExprKind) word (constRows before) (constRows after) /\
  NodesExtend _ (handle ExprKind) word (appRows before) (appRows after) /\
  NodesExtend _ (handle ExprKind) word (lamRows before) (lamRows after) /\
  NodesExtend _ (handle ExprKind) word (forallRows before) (forallRows after) /\
  NodesExtend _ (handle ExprKind) word (letRows before) (letRows after) /\
  NodesExtend _ (handle ExprKind) word (litRows before) (litRows after) /\
  NodesExtend _ (handle ExprKind) word (projRows before) (projRows after).

Lemma narrow before after g i value :
  Extended before after -> exprNarrowNodeAt before g i = Some value ->
  exprNarrowNodeAt after g i = Some value.
Proof.
  intros (N0 & N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9) At.
  unfold exprNarrowNodeAt in *.
  destruct (g =? 0).
  { destruct (nth_error (nodes (bvarRows before)) i) as [v|] eqn:E; [|discriminate].
    rewrite (N0 i v E). exact At. }
  destruct (g =? 1).
  { destruct (nth_error (nodes (fvarRows before)) i) as [v|] eqn:E; [|discriminate].
    rewrite (N1 i v E). exact At. }
  destruct (g =? 2).
  { destruct (nth_error (nodes (sortRows before)) i) as [v|] eqn:E; [|discriminate].
    rewrite (N2 i v E). exact At. }
  destruct (g =? 3).
  { destruct (nth_error (nodes (constRows before)) i) as [v|] eqn:E; [|discriminate].
    rewrite (N3 i v E). exact At. }
  destruct (g =? 5).
  { destruct (nth_error (nodes (lamRows before)) i) as [v|] eqn:E; [|discriminate].
    rewrite (N5 i v E). exact At. }
  destruct (g =? 6).
  { destruct (nth_error (nodes (forallRows before)) i) as [v|] eqn:E; [|discriminate].
    rewrite (N6 i v E). exact At. }
  destruct (g =? 7).
  { destruct (nth_error (nodes (letRows before)) i) as [v|] eqn:E; [|discriminate].
    rewrite (N7 i v E). exact At. }
  destruct (g =? 8).
  { destruct (nth_error (nodes (litRows before)) i) as [v|] eqn:E; [|discriminate].
    rewrite (N8 i v E). exact At. }
  destruct (g =? 9); [|discriminate].
  { destruct (nth_error (nodes (projRows before)) i) as [v|] eqn:E; [|discriminate].
    rewrite (N9 i v E). exact At. }
Qed.

Local Opaque U AguaLArenaHandle.decode AguaLArenaHandle.tier AguaLArenaHandle.isWide AguaLArenaHandle.tag AguaLArenaHandle.index.
Lemma views graph later :
  Extended (persistentExprs graph) later ->
  ExprViewsExtend graph (ExprGraph later (scratchExprs graph) (exprScratchOpen graph)).
Proof.
  intros Ext h node At. unfold exprView in *. cbn [exprScratchOpen].
  destruct (U h <? hmodulus); [|discriminate].
  cbv zeta in At |- *. set (decoded := (@decode ExprKind h)) in *. clearbody decoded.
  destruct ((AguaLArenaHandle.tier decoded =? 0) || exprScratchOpen graph);
    [|discriminate].
  unfold exprRowsAt in *. cbn [persistentExprs scratchExprs].
  destruct (AguaLArenaHandle.tier decoded =? 0); [|exact At].
  destruct (isWide decoded); [|eapply narrow; [exact Ext|exact At]].
  destruct Ext as (_ & _ & _ & _ & Apps & _). unfold exprWideNodeAt in *.
  destruct (nth_error (nodes (appRows (persistentExprs graph)))
    (Z.to_nat (index decoded))) as [v|] eqn:Row; [|discriminate].
  rewrite (Apps _ _ Row). exact At.
Qed.

Lemma rows c m t tail before :
  Footprint c m t -> Added c m t (written c tail) ->
  ExprTierObserved before m (W 0) ->
  exists later, ExprTierObserved later t (W 0) /\ Extended before later.
Proof.
  intros F Add Obs.
  destruct (AguaLPendingPinRows.persistent _ _ _ _ _ _ _ _ F Add
    (expr_bvars _ _ _ Obs)
    ltac:(intros _; exists (field (constructorSchema CBVar) t (W 0) (count (constructorSchema CBVar) m (W 0)) (W 0)); reflexivity)) as (new_bvar & O0 & E0).
  destruct (AguaLPendingPinRows.persistent _ _ _ _ _ _ _ _ F Add
    (expr_fvars _ _ _ Obs)
    ltac:(intros _; exists (field (constructorSchema CFVar) t (W 0) (count (constructorSchema CFVar) m (W 0)) (W 0),
      field (constructorSchema CFVar) t (W 0) (count (constructorSchema CFVar) m (W 0)) (W 1)); reflexivity)) as (new_fvar & O1 & E1).
  destruct (AguaLPendingPinRows.persistent _ _ _ _ _ _ _ _ F Add
    (expr_sorts _ _ _ Obs)
    ltac:(intros _; exists (field (constructorSchema CSort) t (W 0) (count (constructorSchema CSort) m (W 0)) (W 0)); reflexivity)) as (new_sort & O2 & E2).
  destruct (AguaLPendingPinRows.persistent _ _ _ _ _ _ _ _ F Add
    (expr_consts _ _ _ Obs)
    ltac:(intros _; exists (packedFieldLow (constructorSchema CConst) t (W 0) (count (constructorSchema CConst) m (W 0)),
      packedFieldHigh (constructorSchema CConst) t (W 0) (count (constructorSchema CConst) m (W 0))); reflexivity)) as (new_const & O3 & E3).
  destruct (AguaLPendingPinRows.persistent _ _ _ _ _ _ _ _ F Add
    (expr_apps _ _ _ Obs)
    ltac:(intros _; exists (packedFieldLow (constructorSchema CApp) t (W 0) (count (constructorSchema CApp) m (W 0)),
      packedFieldHigh (constructorSchema CApp) t (W 0) (count (constructorSchema CApp) m (W 0))); reflexivity)) as (new_app & O4 & E4).
  destruct (AguaLPendingPinRows.persistent _ _ _ _ _ _ _ _ F Add
    (expr_lams _ _ _ Obs)
    ltac:(intros _; exists (packedFieldLow (constructorSchema CLam) t (W 0) (count (constructorSchema CLam) m (W 0)),
      packedFieldHigh (constructorSchema CLam) t (W 0) (count (constructorSchema CLam) m (W 0))); reflexivity)) as (new_lam & O5 & E5).
  destruct (AguaLPendingPinRows.persistent _ _ _ _ _ _ _ _ F Add
    (expr_foralls _ _ _ Obs)
    ltac:(intros _; exists (packedFieldLow (constructorSchema CForall) t (W 0) (count (constructorSchema CForall) m (W 0)),
      packedFieldHigh (constructorSchema CForall) t (W 0) (count (constructorSchema CForall) m (W 0))); reflexivity)) as (new_forall & O6 & E6).
  destruct (AguaLPendingPinRows.persistent _ _ _ _ _ _ _ _ F Add
    (expr_lets _ _ _ Obs)
    ltac:(intros _; exists (packedFieldLow (constructorSchema CLet) t (W 0) (count (constructorSchema CLet) m (W 0)),
      packedFieldHigh (constructorSchema CLet) t (W 0) (count (constructorSchema CLet) m (W 0)),
      field (constructorSchema CLet) t (W 0) (count (constructorSchema CLet) m (W 0)) (W 1)); reflexivity)) as (new_let & O7 & E7).
  destruct (AguaLPendingPinRows.persistent _ _ _ _ _ _ _ _ F Add
    (expr_lits _ _ _ Obs)
    ltac:(intro H; subst c; exact (AguaLPendingPinRows.literal _ _ _ Add))) as (new_lit & O8 & E8).
  destruct (AguaLPendingPinRows.persistent _ _ _ _ _ _ _ _ F Add
    (expr_projs _ _ _ Obs)
    ltac:(intros _; exists (packedFieldLow (constructorSchema CProj) t (W 0) (count (constructorSchema CProj) m (W 0)),
      field (constructorSchema CProj) t (W 0) (count (constructorSchema CProj) m (W 0)) (W 1),
      packedFieldHigh (constructorSchema CProj) t (W 0) (count (constructorSchema CProj) m (W 0))); reflexivity)) as (new_proj & O9 & E9).
  exists (ExprTables new_bvar new_fvar new_sort new_const new_app new_lam new_forall new_let new_lit new_proj). split.
  - constructor; [exact O0|exact O1|exact O2|exact O3|exact O4|exact O5|exact O6|exact O7|exact O8|exact O9].
  - split; [exact E0|]. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [exact E5|]. split; [exact E6|]. split; [exact E7|]. split; [exact E8|]. exact E9.
Qed.

Theorem expression c m t tail graph :
  Footprint c m t -> Added c m t (written c tail) -> ExprObserved graph m ->
  exists after, ExprObserved after t /\ ExprViewsExtend graph after.
Proof.
  intros F Add [Flag [Low High]].
  destruct (rows _ _ _ _ _ F Add Low) as [later [Obs Ext]].
  exists (ExprGraph later (scratchExprs graph) (exprScratchOpen graph)).
  split; [|exact (views _ _ Ext)]. split.
  - rewrite (flag _ _ _ F). exact Flag.
  - split; [exact Obs|]. constructor.
    + exact (AguaLPendingPinRows.scratch _ _ _ _ _ _ _ _ F Add (expr_bvars _ _ _ High)).
    + exact (AguaLPendingPinRows.scratch _ _ _ _ _ _ _ _ F Add (expr_fvars _ _ _ High)).
    + exact (AguaLPendingPinRows.scratch _ _ _ _ _ _ _ _ F Add (expr_sorts _ _ _ High)).
    + exact (AguaLPendingPinRows.scratch _ _ _ _ _ _ _ _ F Add (expr_consts _ _ _ High)).
    + exact (AguaLPendingPinRows.scratch _ _ _ _ _ _ _ _ F Add (expr_apps _ _ _ High)).
    + exact (AguaLPendingPinRows.scratch _ _ _ _ _ _ _ _ F Add (expr_lams _ _ _ High)).
    + exact (AguaLPendingPinRows.scratch _ _ _ _ _ _ _ _ F Add (expr_foralls _ _ _ High)).
    + exact (AguaLPendingPinRows.scratch _ _ _ _ _ _ _ _ F Add (expr_lets _ _ _ High)).
    + exact (AguaLPendingPinRows.scratch _ _ _ _ _ _ _ _ F Add (expr_lits _ _ _ High)).
    + exact (AguaLPendingPinRows.scratch _ _ _ _ _ _ _ _ F Add (expr_projs _ _ _ High)).
Qed.

End AguaLPendingPinExpression.
Print Assumptions AguaLPendingPinExpression.narrow
  AguaLPendingPinExpression.views
  AguaLPendingPinExpression.rows
  AguaLPendingPinExpression.expression.
