(** Follow the key all the way to each newly live persistent
    row, including a successful growth suffix. This variant of
    ParamRows uses field instead of a partial load and also proves
    that all older parent fields stay fixed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLReadOnlyCalls AguaLPendingParamRows AguaLPendingPinFootprint
  AguaLPendingPinPushes AguaLPendingPinWrites AguaLPendingWorkerScratchRecord
  AguaLArenaWordPushPrefix AguaLArenaWordInternCode AguaLArenaGrowHash
  AguaLPendingLevelParam AguaLFrontIdGet
  AguaLPendingWorkerInternerFrame AguaLPendingPersistentFrame AguaLPendingPersistentCode
  AguaLPendingPoolHistory AguaLPendingParamStartChain.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLReadOnlyCalls AguaLPendingParamStartChain AguaLArenaWordPushPrefix
  AguaLArenaWordInternCode AguaLArenaGrowHash.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamStartIntern.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram W U add mul exec invoke.
Definition Origin key m t := Grows CParam m t /\
  forall i, N CParam m <= U i < N CParam t ->
    Head CParam t i = key /\ readWord m (tier0 1) (W 1) = W 0.
Lemma same key m : Origin key m m.
Proof. split;[split;[apply Z.le_refl|intros;reflexivity]|intros;lia]. Qed.
Lemma high k key j s replies t :
  invoke P (exec P k) "param_push" [W 1;key;j] s = Ok (replies,t) ->
  Origin key (heap s) (heap t).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ (AguaLPendingPinPushes.source CParam) Run)
    as (flag & last & Body & _ & Final). subst t.
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|]. rewrite exec_unroll in Body.
  destruct (word_push_prefix P (exec P k) (constructorSchema CParam) (AguaLPendingPinWrites.post CParam)
    (State (heap s) (localsInit [W 1;key;j])) flag last
    (constructor_schema_wf CParam) eq_refl Body)
    as (mid & Mem & _ & _ & _ & _ & Room & Tail).
  destruct (AguaLPendingWorkerScratchRecord.append CParam k (AguaLPendingPinWrites.post CParam)
    mid flag last (heap s) [key] _ _ Mem Room eq_refl AguaLPendingParamRows.suffix Tail)
    as [_ _ _ Count Fields].
  change (Origin key (heap s) (heap last)).
  destruct (fixed CParam _ _ Count (fun i => Fields i (W 0))) as [More Same].
  split;[exact More|]. intros i Live. rewrite Same in Live. lia.
Qed.
Lemma low k key j s replies t :
  invoke P (exec P k) "param_push" [W 0;key;j] s = Ok (replies,t) ->
  ld64 (heap s) (tier0 1) (W 1) = Ok (W 0) ->
  Origin key (heap s) (heap t).
Proof.
  intros Run Flag.
  destruct (AguaLPendingParamRows.push k (W 0) key [j] s replies t eq_refl Run (W 0) eq_refl)
    as [[Count Old] Fresh]. split.
  - split;[exact Count|]. intros i Inside. exact (Old i Inside (W 0) eq_refl).
  - intros i Added. exact (conj (Fresh i Added) (AguaLFrontIdGet.front_id_ld64 _ _ _ _ Flag)).
Qed.
Local Opaque ld64 X64Words.eqb.
Local Ltac reduce H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
    setLocs setLoc Nat.eqb hd tl negb] in H.
Local Ltac take_call H answers mid Run :=
  lazymatch type of H with
  | context [invoke ?p ?cont ?name ?args ?st] =>
    destruct (invoke p cont name args st) as [[answers mid]|] eqn:Run;
      [|discriminate H]
  end.
Local Ltac hit H :=
  lazymatch type of H with
  | context [X64Words.eqb ?v (W 0)] =>
    destruct (X64Words.eqb v (W 0));reduce H
  end.
Theorem intern k key s vs t :
  invoke P (exec P k) "intern_param" [key] s = Ok (vs,t) ->
  Origin key (heap s) (heap t).
Proof.
  intro Run. destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingLevelParam.intern_code Run)
    as (r & last & Body & _ & Final). subst t.
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|]. rewrite exec_unroll in Body.
  unfold exactWordIntern,wordInternBody,wordScratch,wordFindCall,wordHit,wordOpen,
    wordPushCall,wordReturn,fnvWordExpr in Body.
  cbn [body] in Body. reduce Body.
  take_call Body lv firstState Find.
  pose proof (read_only_call AguaLPendingParamRows.reader P k "param_find" _ _ _ _ AguaLPendingParamRows.readonly eq_refl Find) as Back.
  subst firstState. reduce Body. hit Body.
  2: { injection Body as _ Last. subst last. apply same. }
  destruct (ld64 (heap s) (tier0 1) (W 1)) as [mode|err] eqn:Mode;
    reduce Body; [|discriminate].
  destruct (X64Words.eqb mode (W 0)) eqn:Off; reduce Body.
  - apply X64Words.eqb_spec in Off. subst mode.
    take_call Body pv pushed Push. reduce Body. injection Body as _ Last. subst last.
    exact (low k key _ _ pv pushed Push Mode).
  - take_call Body sv nextState FindS.
    pose proof (read_only_call AguaLPendingParamRows.reader P k "param_find" _ _ _ _ AguaLPendingParamRows.readonly eq_refl FindS) as Back.
    subst nextState. reduce Body. hit Body.
    + take_call Body pv pushed Push. reduce Body. injection Body as _ Last. subst last.
      exact (high k key _ _ pv pushed Push).
    + injection Body as _ Last. subst last. apply same.
Qed.

Lemma names k key s vs t : invoke P (exec P k) "intern_param" [key] s = Ok (vs,t) ->
  Names (heap s) (heap t).
Proof.
  intro Run.
  pose proof (AguaLPendingWorkerInternerFrame.frame CParam k [key] s vs t eq_refl Run) as Frame.
  assert (Each : forall c, CParam <> c -> Grows c (heap s) (heap t)).
  { intros c Other. pose proof (AguaLPendingPinFootprint.other _ _ _ _ Frame Other) as Keep.
    exact (proj1 (fixed c (heap s) (heap t)
      (read_frame_count _ _ _ Keep (W 0) eq_refl)
      (fun i => read_framed_field _ _ _ _ i _ Keep))). }
  split;[apply Each;discriminate|]. split;apply Each;discriminate.
Qed.
Lemma insert k key s vs t : invoke P (exec P k) "intern_param" [key] s = Ok (vs,t) ->
  (forall i, N CParam (heap s) <= U i < N CParam (heap t) -> Head CParam (heap t) i = key ->
    Chain (heap s) key) ->
  Good (heap s) -> Good (heap t).
Proof.
  intros Run New Before i Live.
  apply (extend _ _ _ (names _ _ _ _ _ Run)).
  destruct (intern _ _ _ _ _ Run) as [[Count Old] Fresh].
  destruct (Z_lt_ge_dec (U i) (N CParam (heap s))) as [Inside|Added].
  - rewrite (Old i Inside). exact (Before i Inside).
  - assert (Range : N CParam (heap s) <= U i < N CParam (heap t)) by lia.
    rewrite (proj1 (Fresh i Range)). exact (New i Range (proj1 (Fresh i Range))).
Qed.
Lemma open_intern k key s vs t :
  AguaLPendingPersistentCode.opened (heap s) ->
  invoke P (exec P k) "intern_param" [key] s = Ok (vs,t) ->
  Good (heap s) -> Good (heap t).
Proof.
  intros Flag Run. apply (frame (heap s)).
  apply AguaLPendingPoolHistory.active.
  exact (AguaLPendingPersistentFrame.invoke_frame _ _ "intern_param" _ _ _ _
    AguaLPendingPersistentCode.checked
    (AguaLPendingPersistentFrame.exec_sound _ k AguaLPendingPersistentCode.checked)
    eq_refl ltac:(discriminate) Flag Run).
Qed.
End AguaLPendingParamStartIntern.
