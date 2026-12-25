(** The temporary recursor transaction in gen_rec_check. The generated
    path supplies the record list, both intermediate calls, restoration
    and the last cache flush. No visibility comparison or noncollision
    hypothesis is imposed on saved rows. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLArenaPoolReadback
  AguaLFrontIdGet AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteKeep
  AguaLPendingRuleHistories AguaLPendingRuleRecursor AguaLPendingNameFields
  AguaLPendingNameFrame AguaLPendingRuleCopies AguaLPendingBlockPush AguaLPendingBlockKeep
  AguaLPendingBlockCheck AguaLPendingEnvPush AguaLPendingTempListScratchIwParam
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingRuleBanks AguaLPendingRuleHeaders AguaLPendingRulePointers
  AguaLPendingRuleRestoreBridgeBanks AguaLPendingRuleRestoreBuild AguaLPendingRuleRestoreBridgeGraph
  AguaCheckerSourcePart006 AguaCheckerSourcePart018 AguaLPendingBlockGen
  AguaLPendingRuleRestore AguaLPendingRuleErase AguaLPendingBasisWidth AguaLPendingBlockRecord
  AguaLPendingIwPrefix AguaLPendingIwWrites AguaLPendingBlockTemps AguaLProtectedArray
  AguaCheckerSourcePart007 AguaCheckerSourcePart008 AguaCheckerSourcePart014
  AguaCheckerSourcePart019 AguaCheckerSourcePart043.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLArenaPoolReadback
  AguaLFrontIdGet AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLPendingRuleHistoryWindow
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingIwPrefix AguaLPendingBlockTemps AguaLProtectedArray.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleRestoreBridge.
Local Notation P := AguaCheckerSourceProgram.
Local Notation pool := AguaLEnvRecReadback.active.
Local Notation Row := AguaLPendingNameFields.Row.
Local Notation iw := AguaLPendingBlockRecord.cell.
Local Notation top := AguaLPendingBlockRecord.top.
Local Notation block := AguaLPendingRuleBanks.block.
Local Opaque AguaCheckerSourceProgram W U add sub mul X64Words.eqb ld64 bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Local Notation stable := AguaLPendingRuleRestoreBridgeBanks.stable.
Local Notation earlier := AguaLPendingRuleRestoreBridgeBanks.earlier.
Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.

(** Derive all three intervening facts on the two actual runs.
    The validator may grow IW even if the lambda walk abandons a prefix. *)
Lemma middle k a flush b args rules c :
  PoolSmall a ->
  run P k "flush_caches" [] a = Ok (flush,b) ->
  run P k "class_recs_rules_ok" args b = Ok (rules,c) ->
  Keep (pool a) c /\ Grows a c /\ (forall q, Row c q -> Row a q).
Proof.
  intros Size First Second.
  destruct (block k "flush_caches" [] a flush b eq_refl Size First) as [Small Before].
  destruct (block k "class_recs_rules_ok" args b rules c eq_refl Small Second)
    as [Bound After].
  split.
  - split;[exact Bound|]. intros i v Read. exact (After i v (Before i v Read)).
  - split.
    + exact (chain a b c (quiet_run "flush_caches" k [] a flush b eq_refl First)
        (AguaLPendingRuleRestoreBridgeGraph.rules k args b rules c Second)).
    + intros q Present.
      exact (earlier k "flush_caches" [] a flush b eq_refl First q
        (earlier k "class_recs_rules_ok" args b rules c eq_refl Second q Present)).
Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation Good := (AguaLPendingRuleRestore.Good input pins).
Local Notation Live := AguaLPendingRuleBanks.Live.
Local Notation Published := (AguaLPendingRuleRecursor.Published input pins).
Local Notation At := (site abiFuelM (loaded input pins)).

Lemma frame k f args m vs t :
  stable f = true ->
  AguaLPendingBlockCheck.supported f (List.length args) = true ->
  Good m -> run P k f args m = Ok (vs,t) -> Good t.
Proof.
  intros Safe Supported [Size [Valid Known]] Call.
  pose proof (block k f args m vs t Supported Size Call) as Kept.
  split;[exact (proj1 Kept)|].
  exact (AguaLPendingRuleBanks.transport input pins m t Kept
    (earlier k f args m vs t Safe Call) Valid Known).
Qed.

Lemma temporary_path k shape cvs n classes major v m vs a flush b args rules c values t :
  Good m ->
  run P k "class_fe_r" [shape;cvs;n;classes;major;v] m = Ok (vs,a) ->
  run P k "flush_caches" [] a = Ok (flush,b) ->
  run P k "class_recs_rules_ok" args b = Ok (rules,c) ->
  run P k "gen_rec_check_pop_all"
    [hd (W 0) vs;hd (W 0) (tl vs);hd (W 0) (tl (tl vs))] c = Ok (values,t) ->
  Good t /\ U (hd (W 0) values) = U v.
Proof.
  intros Start Push Clear Check Pop.
  pose proof (proj1 (block k "class_fe_r" [shape;cvs;n;classes;major;v]
    m vs a eq_refl (proj1 Start) Push)) as Small.
  destruct (middle k a flush b args rules c Small Clear Check) as (Prefix & Work & Bank).
  exact (AguaLPendingRuleRestoreBuild.paired input pins k shape cvs n classes major v m vs a c
    k values t Start Push Prefix Work Bank Pop).
Qed.

Local Tactic Notation "read_one" ident(Body) ident(x) :=
  match type of Body with
  | context [ld64 ?m ?a ?i] =>
      destruct (ld64 m a i) as [x|err];reduce_body Body;[|discriminate Body]
  end.
Local Tactic Notation "next_call" ident(Body) ident(out) ident(mid) ident(Inv) :=
  rewrite invoke_from_run in Body;cbn [heap setLoc setHeap] in Body;
  match type of Body with
  | context [run ?pgm ?fuel ?f ?args ?mem0] =>
      destruct (run pgm fuel f args mem0) as [[out mid]|err] eqn:Inv;
        reduce_body Body;[|discriminate Body]
  end.

Theorem generate fuel args m values t :
  Good m -> run P fuel "gen_rec_check" args m = Ok (values,t) ->
  Good t /\ U (hd (W 0) values) = U (localsInit args 0).
Proof.
  intros Start Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBlockGen.gen_rec_check_code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & Result & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0603 body] in Body. reduce_body Body.
  next_call Body prepared pre Prep.
  read_one Body majors. read_one Body num.
  next_call Body temp a Push.
  next_call Body clear b Flush.
  read_one Body ptr. read_one Body count.
  next_call Body rules c Check.
  next_call Body restored popped Pop.
  next_call Body flushed after Done.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setLocs] in Final.
  pose proof (frame k "gen_rec_check_prep" _ m prepared pre eq_refl eq_refl Start Prep)
    as Ready.
  destruct (temporary_path k (localsInit args 1) (hd (W 0) (tl prepared))
    (hd (W 0) (tl (tl prepared))) majors num (localsInit args 0) pre temp a clear b
    _ rules c restored popped Ready Push Flush Check Pop) as [Valid View].
  rewrite Result,Final.
  exact (conj (frame k "flush_caches" [] popped flushed after eq_refl eq_refl Valid Done) View).
Qed.

Theorem wrapper fuel args m values t :
  Good m -> run P fuel "check_block_rec" args m = Ok (values,t) ->
  Good t /\ U (hd (W 0) values) = U (localsInit args 0).
Proof.
  intros Start Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBlockGen.check_block_rec_code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & Result & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0202 body] in Body. reduce_body Body.
  next_call Body out next Call.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setLocs] in Final.
  rewrite Result,Final. exact (generate k _ m out next Start Call).
Qed.

Theorem reached owner k outputs f es s args vs t :
  At owner (Datatypes.S k) (Call outputs f es) s ->
  (f = "gen_rec_check" \/ f = "check_block_rec") ->
  invoke P (exec P k) f args s = Ok (vs,t) ->
  Live (heap s) -> Published (heap s) ->
  (Live (heap t) /\ Published (heap t)) /\ U (hd (W 0) vs) = U (localsInit args 0).
Proof.
  intros Path Choice Call Valid Known.
  assert (Start : Good (heap s)).
  { split;[exact (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ Path)|].
    exact (conj Valid Known). }
  pose proof (as_run _ _ _ _ _ _ Call) as Exec.
  assert (EndState : Good (heap t) /\ U (hd (W 0) vs) = U (localsInit args 0)).
  { destruct Choice as [-> | ->].
    - exact (generate k args (heap s) vs (heap t) Start Exec).
    - exact (wrapper k args (heap s) vs (heap t) Start Exec). }
  exact (conj (proj2 (proj1 EndState)) (proj2 EndState)).
Qed.
End Loaded.
End AguaLPendingRuleRestoreBridge.
Print Assumptions ConLeche.AguaLPendingRuleRestoreBridge.AguaLPendingRuleRestoreBridge.middle
  ConLeche.AguaLPendingRuleRestoreBridge.AguaLPendingRuleRestoreBridge.frame
  ConLeche.AguaLPendingRuleRestoreBridge.AguaLPendingRuleRestoreBridge.temporary_path
  ConLeche.AguaLPendingRuleRestoreBridge.AguaLPendingRuleRestoreBridge.generate
  ConLeche.AguaLPendingRuleRestoreBridge.AguaLPendingRuleRestoreBridge.wrapper
  ConLeche.AguaLPendingRuleRestoreBridge.AguaLPendingRuleRestoreBridge.reached.
