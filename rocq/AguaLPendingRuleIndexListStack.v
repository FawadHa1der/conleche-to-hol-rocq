(** A proof of provenance on the occupied prefix of array 135 can be
    extended through a reached successful push. Recover the actual
    last pointer and height from the store and guards. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLProtectedArray
  AguaLEnvPromoteFrame AguaLEnvPromoteFlow AguaLEnvPromoteNew
  AguaLEnvPromoteRecords AguaLEnvPromoteStores AguaLErecStoredFields
  AguaLPendingRuleHistories AguaLPendingRuleRecursor AguaLPendingRuleBanks
  AguaLPendingRuleHeaders AguaLPendingRuleIndex AguaLPendingRuleIndexConsts
  AguaLPendingRuleRomSpan AguaLPendingRuleRomCi AguaLPendingRuleStored
  AguaLPendingBasisWidth AguaLPendingTempListScratchIwParam
  AguaLPendingBlockRecord AguaLPendingPinReadLevel
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaCheckerSourcePart014 AguaCheckerSourcePart015
  AguaCheckerSourcePart038 AguaCheckerSourcePart041 AguaLPendingRuleIndexList
  AguaLPendingEnvPush AguaLPendingRulePublish AguaLPendingRuleRomResolved
  AguaLPresizeLoaded AguaLAbiInitialHeap.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLProtectedArray AguaLPendingRuleHistoryWindow
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleIndexListStack.
Local Notation P := AguaCheckerSourceProgram.
Local Notation pool := AguaLEnvRecReadback.active.
Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.
Local Notation initial := AguaLPendingRuleRecursor.initial.
Local Notation reached := AguaLPendingRuleHistoryAllocation.reached.
Local Opaque AguaCheckerSourceProgram W U add sub abiFuelM exec invoke run ld64 bound set64 X64Words.eqb.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.


Local Notation slot := (tier0 135).
Definition count m := readWord m (tier0 1) (W 128).
Definition safe f := AguaLPendingRuleIndex.writes f || String.eqb f "env_erase" ||
  String.eqb f "erase_installed" || String.eqb f "erec_rd1".
Lemma check : arrayProgramSafeb 1 safe P = true /\ arrayProgramSafeb 135 safe P = true.
Proof. vm_compute. split;reflexivity. Qed.
Lemma same k name args m vs t :
  safe name = true -> run P k name args m = Ok (vs,t) ->
  count t = count m /\ words t slot = words m slot.
Proof.
  intros Member Run.
  pose proof (call_array_preserved 1 safe P k name args (State m (localsInit [])) vs
    (State t (localsInit [])) (array_program_closed _ _ _ (proj1 check)) Member
    (from_run _ _ _ _ _ _ Run) (tier0 1) eq_refl) as C.
  split.
  - cbn [heap] in C. unfold count,readWord. now rewrite C.
  - exact (call_array_preserved 135 safe P k name args (State m (localsInit [])) vs
      (State t (localsInit [])) (array_program_closed _ _ _ (proj2 check)) Member
      (from_run _ _ _ _ _ _ Run) slot eq_refl).
Qed.

Local Transparent ld64.
Theorem push k v p m vs t :
  run P k "env_push" [v;p] m = Ok (vs,t) ->
  U (count t) = U (count m) + 1 /\
  (forall i q, U i < U (count t) -> ld64 t slot i = Ok q ->
    q = p \/ (U i < U (count m) /\ ld64 m slot i = Ok q)).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingEnvPush.lookup_push
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final).
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0455 body] in Body. reduce_body Body.
  destruct (X64Words.eqb (add v (W 1)) (W 0));reduce_body Body;[discriminate|].
  destruct (U (W 4294967295) <? U p);reduce_body Body;[discriminate|].
  destruct (ld64 m (tier0 136) (add p (W 1))) as [key|err];reduce_body Body;[|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "env_row_set" [key;add v (W 1);p] m) as [[ret after]|err] eqn:Rows;
    reduce_body Body;[|discriminate].
  destruct (ld64 after (tier0 1) (W 128)) as [top|err] eqn:Load;reduce_body Body;[|discriminate].
  destruct (X64Words.eqb (add top (W 1)) (W 0)) eqn:Guard;reduce_body Body;[discriminate|].
  destruct (bound top (words after slot)) eqn:Slot;reduce_body Body;[|discriminate].
  destruct (bound (W 128) (words (set64 after slot top p) (tier0 1))) eqn:Height;
    reduce_body Body;[|discriminate].
  injection Body as Signal Done. subst last.
  pose proof (f_equal heap Final) as End. cbn [heap setHeap] in End. subst t.
  destruct (same k "env_row_set" _ _ _ _ eq_refl Rows) as [Control Slots].
  assert (Top : count m = top).
  { rewrite <- Control. exact (front_id_ld64 _ _ _ _ Load). }
  assert (After : count (set64 (set64 after slot top p) (tier0 1) (W 128)
    (add top (W 1))) = add top (W 1)).
  { unfold count. exact (read_word_here _ _ _ _ Height). }
  rewrite After.
  rewrite (AguaLPendingEnvPush.no_wrap _ Guard),Top. split;[reflexivity|].
  intros i q Earlier Read.
  rewrite AguaLPendingRuleBanks.separate in Read by discriminate.
  destruct (X64Words.eqb top i) eqn:Eq.
  - apply X64Words.eqb_spec in Eq. subst i. left.
    rewrite (AguaLPendingRuleBanks.at_write _ _ _ p Slot) in Read.
    now injection Read.
  - apply X64Words.eqb_false in Eq. right. split.
    + assert (Diff : U top <> U i) by (intro E;apply Eq;exact (U_injective _ _ E)). lia.
    + pose proof (AguaLPendingRuleBanks.earlier _ _ _ p _ q Eq Read) as Prior.
      unfold ld64 in Prior. rewrite Slots in Prior. exact Prior.
Qed.
Local Opaque ld64.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation Fits := (AguaLPendingRuleHeaders.Fits input pins).
Local Notation Live := AguaLPendingRuleBanks.Live.
Local Notation Published := (AguaLPendingRuleRecursor.Published input pins).
Definition Stack m := forall i p, U i < U (count m) -> ld64 m slot i = Ok p -> Fits m p.

Lemma empty : Stack (loaded input pins).
Proof.
  intros i p Inside Read.
  assert (Zero : count (loaded input pins) = W 0).
  { unfold count,loaded,AguaLAbiInitialHeap.initialHeap,readWord.
    apply AguaLPresizeLoaded.load_heap_zero. }
  assert (Z0 : U (W 0) = 0) by (rewrite U_W;reflexivity).
  rewrite Zero,Z0 in Inside. pose proof (U_range i). lia.
Qed.

Theorem reached_push owner k outputs es s args vs t :
  At owner (Datatypes.S k) (Call outputs "env_push" es) s ->
  evalArgs es s = Ok args ->
  invoke P (exec P k) "env_push" args s = Ok (vs,t) ->
  Live (heap s) -> Published (heap s) -> Stack (heap s) ->
  Live (heap t) /\ Published (heap t) /\ Stack (heap t).
Proof.
  intros Site Args Call Live0 Pub0 Old.
  destruct (AguaLPendingRuleRomResolved.preserve input pins owner k outputs es s args vs t
    Site Args Call Live0 Pub0) as [Live1 Pub1].
  split;[exact Live1|]. split;[exact Pub1|].
  destruct (AguaLPendingRulePublish.pair input pins _ _ _ _ _ _ Site Args)
    as (v & p & Shape). subst args.
  pose proof (as_run _ _ _ _ _ _ Call) as Run.
  pose proof (AguaLPendingRuleBanks.block k "env_push" [v;p] _ _ _ eq_refl
    (reached _ _ _ _ _ _ Site) Run) as Prior.
  intros i q Range Read.
  destruct (proj2 (push _ _ _ _ _ _ Run) i q Range Read) as [New|[Earlier From]].
  - subst q. exact (proj1 (AguaLPendingRuleHeaders.rows input pins (heap t))
      (conj Live1 Pub1) p (proj1 (AguaLPendingRuleBanks.push _ _ _ _ _ _ Run))).
  - exact (AguaLPendingRuleHeaders.later input pins (heap s) (heap t) q Prior
      (Old i q Earlier From)).
Qed.

Local Transparent ld64.
Lemma erase k args m vs t :
  PoolSmall m -> Stack m -> run P k "erase_installed" args m = Ok (vs,t) -> Stack t.
Proof.
  intros Small Old Run. destruct (same k "erase_installed" _ _ _ _ eq_refl Run) as [Top Slots].
  intros i p Index Read. rewrite Top in Index. unfold ld64 in Read. rewrite Slots in Read.
  exact (AguaLPendingRuleHeaders.later input pins m t p
    (AguaLPendingRuleBanks.block k "erase_installed" args m vs t eq_refl Small Run)
    (Old i p Index Read)).
Qed.
Local Opaque ld64.
Lemma ready m stamp d n :
  Stack m -> d = sub (count m) (W 1) -> U n <= U (count m) ->
  AguaLPendingRuleIndex.Ready input pins m stamp d n.
Proof.
  intros Good Eq Room p (j & Range & Visible & Read). subst d.
  rewrite AguaLPendingRuleIndex.advance in Read.
  refine (Good _ _ _ Read).
  unfold AguaLPendingRuleIndex.back. rewrite U_W,Z.mod_small by (pose proof (U_range (count m));lia).
  lia.
Qed.
End Loaded.
End AguaLPendingRuleIndexListStack.
Print Assumptions ConLeche.AguaLPendingRuleIndexListStack.AguaLPendingRuleIndexListStack.check
  ConLeche.AguaLPendingRuleIndexListStack.AguaLPendingRuleIndexListStack.same
  ConLeche.AguaLPendingRuleIndexListStack.AguaLPendingRuleIndexListStack.push
  ConLeche.AguaLPendingRuleIndexListStack.AguaLPendingRuleIndexListStack.empty
  ConLeche.AguaLPendingRuleIndexListStack.AguaLPendingRuleIndexListStack.reached_push
  ConLeche.AguaLPendingRuleIndexListStack.AguaLPendingRuleIndexListStack.erase
  ConLeche.AguaLPendingRuleIndexListStack.AguaLPendingRuleIndexListStack.ready.
