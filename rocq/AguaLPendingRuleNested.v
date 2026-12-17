(** The remapping path creates a fresh eleven-word descriptor for
    every nested rule. Its level pointer and count are set independently
    of all input descriptor fields. The pointer list is built on return
    from the recursion, so keep the first descriptor through the suffix. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLErecStoredFields
  AguaLPendingRuleStartFill AguaLPendingRuleHistories AguaLPendingRuleRecursor
  AguaLPendingRuleCopies AguaLPendingRuleBanks AguaLPendingBasisWidth
  AguaLPendingBlockRecord AguaLPendingRulePointers AguaLPendingBlockCopy
  AguaCheckerSourcePart051.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLPendingRuleHistoryWindow.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleNested.
Local Notation P := AguaCheckerSourceProgram.

Local Notation pool := AguaLEnvRecReadback.active.
Local Notation iw := AguaLPendingBlockRecord.cell.
Local Notation block := AguaLPendingRuleBanks.block.
Lemma nested_code : lookup P "tgt_rule_nested" = Some AguaCheckerSourceFn1646.
Proof. reflexivity. Qed.
Lemma remap_code : lookup P "tgt_stored_rules_remap" = Some AguaCheckerSourceFn1648.
Proof. reflexivity. Qed.
Lemma eleven : U (W 11) = 11.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb ld64 bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Lemma unchanged m p v :
  span (set64 m (tier0 136) p v) = span m.
Proof.
  unfold span,AguaLEnvRecReadback.active. rewrite !firstn_length.
  rewrite read_word_set64_other by discriminate. now rewrite size_set64.
Qed.
Lemma grow_go fuel d src n m vs t :
  run P fuel "er_from_iw_go" [d;src;n] m = Ok (vs,t) -> span t = span m.
Proof.
  revert d src n m vs t.
  induction fuel as [|k IH]; intros d src n m vs t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBlockCopy.iw_loop_code
      (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final);
      [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaLPendingBlockCopy.copy_loop body] in Body.
  reduce_body Body.
  destruct (X64Words.eqb n (W 0)); reduce_body Body.
  - injection Body as Signal StateEq. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. now subst t.
  - destruct (ld64 m (tier0 200) src) as [v|err]; reduce_body Body; [|discriminate].
    destruct (bound d (words m (tier0 136))); reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setHeap] in Body.
    destruct (run P k "er_from_iw_go"
      [add d (W 1);add src (W 1);sub n (W 1)] (set64 m (tier0 136) d v))
      as [[rs next]|err] eqn:Tail; reduce_body Body; [|discriminate].
    injection Body as Signal StateEq. subst last.
    apply (f_equal heap) in Final. cbn [heap setHeap setLoc] in Final. subst t.
    rewrite (IH _ _ _ _ _ _ Tail). apply unchanged.
Qed.
Lemma from_iw fuel src n m vs t :
  PoolSmall m ->
  run P fuel "er_from_iw" [src;n] m = Ok (vs,t) ->
  exists d, vs = [d;n] /\ U d + U n = span t.
Proof.
  intros Small Run. destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBlockCopy.iw_code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & Values & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaLPendingBlockCopy.wrapper body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "erec_alloc" [n] m)
    as [[bases mid]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "er_from_iw_go" [hd (W 0) bases;src;n] mid)
    as [[rs next]|err] eqn:Walk; reduce_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig last vs.
  apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
  exists (hd (W 0) bases). split; [reflexivity|].
  rewrite (grow_go _ _ _ _ _ _ _ Walk).
  symmetry. exact (proj2 (AguaLPendingRuleRecursor.reservation _ _ _ _ _ Small Alloc)).
Qed.

Lemma nested fuel src d n e count m vs t :
  PoolSmall m ->
  run P fuel "tgt_rule_nested" [src;d;n;e;count] m = Ok (vs,t) ->
  U (hd (W 0) vs) + 11 <= span t /\
  cell t (hd (W 0) vs) 4 = d /\ cell t (hd (W 0) vs) 5 = n.
Proof.
  intros Small Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ nested_code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & Values & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1646 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "erec_alloc" [W 11] m) as [[bases reserved]|err] eqn:Alloc;
    reduce_body Body;[|discriminate].
  pose proof (proj2 (AguaLPendingRuleRecursor.reservation _ _ _ _ _ Small Alloc)) as High.
  rewrite eleven in High. pose proof (limit reserved) as Capacity.
  repeat match type of Body with
  | context [if bound ?i ?xs then _ else _] =>
      let Slot := fresh "Slot" in
      destruct (bound i xs) eqn:Slot;reduce_body Body;[|discriminate Body]
  | context [ld64 ?state ?array ?i] =>
      let v := fresh "value" in
      destruct (ld64 state array i) as [v|err];reduce_body Body;[|discriminate Body]
  end.
  injection Body as Signal Done. subst sig last vs.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t.
  cbn [retVal hd]. split.
  - rewrite !unchanged. lia.
  - unfold cell. split;
      repeat (rewrite read_word_set64_index by (apply AguaLPendingBlockRecord.separate;lia));
      apply read_word_here;assumption.
Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation Vector := (AguaLPendingRuleCopies.Vector input pins).
Local Notation Ready := (AguaLPendingRuleCopies.Ready input pins).
Local Notation Sources := (AguaLPendingRuleCopies.Sources input pins).
Definition Pointed m p := U p + 11 <= span m /\ Ready m (span m) p.
Definition Rows m src n := AguaLPendingRulePointers.Vector (Pointed m) m src n.
Lemma sources m src n : Rows m src n -> Sources m (span m) src n.
Proof.
  intros All j p Index Read. pose proof (proj2 (All j Index)) as AtCell.
  pose proof (front_id_ld64 _ _ _ _ Read) as Value.
  change (iw m (add src (W j)) = p) in Value. rewrite Value in AtCell. exact AtCell.
Qed.
Lemma reuse m t d n :
  Keep (pool m) t ->
  Vector m (span m) d n -> Vector t (span t) d n.
Proof.
  intros Keep0 [Room Origin]. split;[pose proof (proj1 (kept m t 0 0 Keep0));lia|].
  pose proof (AguaLPendingRuleStartFill.prefix m t d n Room Keep0) as Same.
  destruct Origin as [k es s src d n vs u previous Site Args Call Keep1
    |k es s src d n u previous Site Args Call Keep1].
  - exact (AguaLPendingRuleRecursor.FromRom input pins k es s src d n vs u t
      Site Args Call (AguaLPendingRuleCopies.compose _ _ _ _ _ Keep1 Same)).
  - exact (AguaLPendingRuleRecursor.FromNested input pins k es s src d n u t
      Site Args Call (AguaLPendingRuleCopies.compose _ _ _ _ _ Keep1 Same)).
Qed.
Lemma preserve m t p :
  Keep (pool m) t -> Pointed m p -> Pointed t p.
Proof.
  intros Keep0 [Room Valid]. split;[pose proof (proj1 (kept m t 0 0 Keep0));lia|].
  assert (Same : forall j, 0 <= j < 11 -> cell t p j = cell m p j).
  { intros j Range. unfold cell. apply (proj2 (kept m t 0 0 Keep0)).
    - rewrite (AguaLErecStoredFields.address p 11 j Range) by (pose proof (limit m);lia). lia.
    - lia. }
  unfold AguaLPendingRuleCopies.Ready.
  rewrite (Same 3 ltac:(lia)),(Same 4 ltac:(lia)),(Same 5 ltac:(lia)).
  intros Live Many. exact (reuse _ _ _ _ Keep0 (Valid Live Many)).
Qed.
Lemma prepend k row src n m values t :
  PoolSmall m -> Pointed m row -> Rows m src n ->
  run P k "sl_cons" [row;src;n] m = Ok (values,t) ->
  Rows t (hd (W 0) values) (hd (W 0) (tl values)).
Proof.
  intros Small Head Tail Run.
  pose proof (block k "sl_cons" [row;src;n] m values t eq_refl Small Run) as Keep0.
  pose proof (AguaLPendingRulePointers.cons (Pointed m) k row src n m values t Run Head Tail) as Out.
  intros j Index. destruct (Out _ Index) as [Bound Ready0].
  exact (conj Bound (preserve _ _ _ Keep0 Ready0)).
Qed.

(** No width or provenance of an incoming descriptor is needed here.
    Every output gets its vector from the actual level-list arguments. *)
Theorem remap fuel src count d n e len m vs t :
  PoolSmall m -> Vector m (span m) d n ->
  run P fuel "tgt_stored_rules_remap" [src;count;d;n;e;len] m = Ok (vs,t) ->
  Rows t (hd (W 0) vs) (hd (W 0) (tl vs)).
Proof.
  revert src count m vs t. induction fuel as [|k IH]; intros src count m vs t Small Levels Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ remap_code
      (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & Values & Final);
      [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1648 body] in Body. reduce_body Body.
  destruct (X64Words.eqb count (W 0));reduce_body Body.
  - injection Body as Signal Done. subst sig vs. cbn [retVal hd tl].
    intros j Inside. rewrite zero_unsigned in Inside. lia.
  - destruct (ld64 m (tier0 200) src) as [p|err];reduce_body Body;[|discriminate].
    rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run P k "tgt_rule_nested" [p;d;n;e;len] m)
      as [[oneRow mid]|err] eqn:One;reduce_body Body;[|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "tgt_stored_rules_remap" [add src (W 1);sub count (W 1);d;n;e;len] mid)
      as [[rest later]|err] eqn:Tail;reduce_body Body;[|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "sl_cons" [hd (W 0) oneRow;hd (W 0) rest;hd (W 0) (tl rest)] later)
      as [[out after]|err] eqn:Cons;reduce_body Body;[|discriminate].
    injection Body as Signal Done. subst sig last vs. cbn [retVal hd tl].
    apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
    pose proof (block k "tgt_rule_nested" [p;d;n;e;len] m oneRow mid eq_refl Small One) as First.
    pose proof (reuse _ _ _ _ First Levels) as Current.
    destruct (nested _ _ _ _ _ _ _ _ _ Small One) as (Fit & Base & Count).
    assert (Head : Pointed mid (hd (W 0) oneRow)).
    { split; [exact Fit|]. unfold AguaLPendingRuleCopies.Ready. rewrite Base,Count.
      intros _ _. exact Current. }
    pose proof (block k "tgt_stored_rules_remap" [add src (W 1);sub count (W 1);d;n;e;len]
      mid rest later eq_refl (proj1 First) Tail) as Second.
    pose proof (IH _ _ _ _ _ (proj1 First) Current Tail) as Rows0.
    exact (prepend _ _ _ _ _ _ _ (proj1 Second) (preserve _ _ _ Second Head) Rows0 Cons).
Qed.
End Loaded.
End AguaLPendingRuleNested.
Print Assumptions ConLeche.AguaLPendingRuleNested.AguaLPendingRuleNested.nested_code
  ConLeche.AguaLPendingRuleNested.AguaLPendingRuleNested.remap_code
  ConLeche.AguaLPendingRuleNested.AguaLPendingRuleNested.eleven
  ConLeche.AguaLPendingRuleNested.AguaLPendingRuleNested.unchanged
  ConLeche.AguaLPendingRuleNested.AguaLPendingRuleNested.grow_go
  ConLeche.AguaLPendingRuleNested.AguaLPendingRuleNested.from_iw
  ConLeche.AguaLPendingRuleNested.AguaLPendingRuleNested.nested
  ConLeche.AguaLPendingRuleNested.AguaLPendingRuleNested.sources
  ConLeche.AguaLPendingRuleNested.AguaLPendingRuleNested.reuse
  ConLeche.AguaLPendingRuleNested.AguaLPendingRuleNested.preserve
  ConLeche.AguaLPendingRuleNested.AguaLPendingRuleNested.prepend
  ConLeche.AguaLPendingRuleNested.AguaLPendingRuleNested.remap.
