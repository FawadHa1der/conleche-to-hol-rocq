(** Only a surviving nonzero stamp creates an obligation. The descending
    slot and stamp can each wrap. Track their word arithmetic even when
    visibility is smaller than the number of entries being indexed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLProtectedArray
  AguaLPendingRuleHistories AguaLPendingRuleRecursor AguaLPendingRuleBanks
  AguaLPendingRuleHeaders AguaLPendingRuleErase AguaLPendingNameFields
  AguaLPendingBasisWidth AguaLPendingTempListScratchIwParam
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaCheckerSourcePart014 AguaCheckerSourcePart023.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLProtectedArray
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleIndex.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Row := AguaLPendingNameFields.Row.
Local Notation pool := AguaLEnvRecReadback.active.

Lemma code : lookup P "index_promoted" = Some AguaCheckerSourceFn0752.
Proof. reflexivity. Qed.

Definition writes f := String.eqb f "env_ix" || String.eqb f "env_row_set".
Lemma stack_safe : arrayProgramSafeb 135 writes P = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb ld64 bound set64
  exec invoke run abiFuelM.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Definition back d j := W (U d - j).
Lemma start d : back d 0 = d.
Proof. unfold back. rewrite Z.sub_0_r. exact (W_U d). Qed.
Lemma advance d j : back (sub d (W 1)) j = back d (j+1).
Proof.
  assert (One : U (W 1) = 1) by (rewrite U_W;reflexivity).
  unfold back. rewrite sub_unsigned,One.
  replace ((U d - 1) mod wordModulus - j)
    with ((U d - 1) mod wordModulus + -j) by lia.
  rewrite W_add_mod. f_equal. lia.
Qed.

Lemma read fuel p m vs t :
  run P fuel "erec_rd1" [p] m = Ok (vs,t) -> t = m.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingRuleRecursor.read_tag_code
    (from_run _ _ _ _ _ _ Run)) as (sig & u & Body & _ & Last).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0476 body] in Body. reduce_body Body.
  destruct (ld64 m (tier0 136) p);reduce_body Body;[|discriminate].
  injection Body as Signal Done. subst u. exact (f_equal heap Last).
Qed.

Lemma store fuel h stamp p m vs t :
  run P fuel "env_row_set" [h;stamp;p] m = Ok (vs,t) ->
  words t (tier0 135) = words m (tier0 135) /\
  forall q, Row t q -> Row m q \/ (q = p /\ stamp <> W 0).
Proof.
  intro Run. split.
  - exact (call_array_preserved 135 writes P fuel "env_row_set" [h;stamp;p]
      (State m (localsInit [])) vs (State t (localsInit []))
      (array_program_closed _ _ _ stack_safe) eq_refl
      (from_run _ _ _ _ _ _ Run) (tier0 135) eq_refl).
  - intros q Here. destruct (X64Words.eqb stamp (W 0)) eqn:Zero.
    + apply X64Words.eqb_spec in Zero. subst stamp. left.
      exact (AguaLPendingRuleErase.clear fuel h p m vs t Run q Here).
    + apply X64Words.eqb_false in Zero.
      destruct (proj2 (AguaLPendingRuleBanks.install _ _ _ _ _ _ _ Zero Run) q Here)
        as [New|Old]; [right;exact (conj New Zero)|left;exact Old].
Qed.

Definition Selected m stamp d n p :=
  exists j, 0 <= j < U n /\ back stamp j <> W 0 /\
    ld64 m (tier0 135) (back d j) = Ok p.

Local Transparent ld64.
Lemma lift m t stamp d n p :
  words t (tier0 135) = words m (tier0 135) ->
  X64Words.eqb n (W 0) = false ->
  Selected t (sub stamp (W 1)) (sub d (W 1)) (sub n (W 1)) p ->
  Selected m stamp d n p.
Proof.
  intros Stack Nonzero (j & Range & Live & Read).
  exists (j+1). split.
  - rewrite (AguaLPendingBasisWidth.pred _ Nonzero) in Range. lia.
  - rewrite advance in Live,Read. split;[exact Live|].
    unfold ld64 in *. rewrite Stack in Read. exact Read.
Qed.
Local Opaque ld64.

Theorem walk fuel stamp d n m vs t :
  run P fuel "index_promoted" [stamp;d;n] m = Ok (vs,t) ->
  words t (tier0 135) = words m (tier0 135) /\
  forall p, Row t p -> Row m p \/ Selected m stamp d n p.
Proof.
  revert stamp d n m vs t. induction fuel as [|k IH];intros stamp d n m vs t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ code
      (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final);
    [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0752 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty;reduce_body Body.
  - injection Body as Signal Done. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    split;[reflexivity|intros q Here;left;exact Here].
  - destruct (ld64 m (tier0 135) d) as [p|err] eqn:Load;reduce_body Body;[|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "erec_rd1" [add p (W 1)] m) as [[key saved]|err] eqn:Get;
      reduce_body Body;[|discriminate].
    pose proof (read _ _ _ _ _ Get) as Eq. subst saved.
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "env_row_set" [hd (W 0) key;stamp;p] m)
      as [[rows mid]|err] eqn:SetRow;reduce_body Body;[|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "index_promoted" [sub stamp (W 1);sub d (W 1);sub n (W 1)] mid)
      as [[reply final]|err] eqn:More;reduce_body Body;[|discriminate].
    injection Body as Signal Done. subst last.
    apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
    destruct (store _ _ _ _ _ _ _ SetRow) as [Stack Head].
    destruct (IH _ _ _ _ _ _ More) as [Rest Tail].
    split;[exact (eq_trans Rest Stack)|]. intros q Here.
    destruct (Tail q Here) as [Prior|Later].
    + destruct (Head q Prior) as [Old|[New Visible]];[left;exact Old|].
      subst q. right. exists 0. rewrite !start. split;[|exact (conj Visible Load)].
      pose proof (AguaLPendingBasisWidth.pred _ Empty). pose proof (U_range (sub n (W 1))). lia.
    + right. exact (lift m mid stamp d n q Stack Empty Later).
Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation Fits := (AguaLPendingRuleHeaders.Fits input pins).
Local Notation Published := (AguaLPendingRuleRecursor.Published input pins).
Local Notation Live := AguaLPendingRuleBanks.Live.
Local Notation rows := (AguaLPendingRuleHeaders.rows input pins).

Definition Ready m stamp d n := forall p, Selected m stamp d n p -> Fits m p.
Theorem preserve k stamp d n m vs t :
  PoolSmall m -> run P k "index_promoted" [stamp;d;n] m = Ok (vs,t) ->
  Ready m stamp d n -> Live m -> Published m -> Live t /\ Published t.
Proof.
  intros Small Run New Valid Known.
  pose proof (preserved (pool m) k "index_promoted" [stamp;d;n]
    (State m (localsInit [])) vs (State t (localsInit [])) eq_refl
    (AguaLPendingRuleRecursor.initial m Small) (from_run _ _ _ _ _ _ Run)) as Keep0.
  apply (proj2 (rows t)). intros p Here.
  apply (AguaLPendingRuleHeaders.later input pins m t p Keep0).
  destruct (proj2 (walk _ _ _ _ _ _ _ Run) p Here) as [Old|Current].
  - exact (proj1 (rows m) (conj Valid Known) p Old).
  - exact (New p Current).
Qed.
Theorem reached owner k outputs es s stamp d n vs t :
  At owner (Datatypes.S k) (Call outputs "index_promoted" es) s ->
  evalArgs es s = Ok [stamp;d;n] ->
  invoke P (exec P k) "index_promoted" [stamp;d;n] s = Ok (vs,t) ->
  Ready (heap s) stamp d n -> Live (heap s) -> Published (heap s) ->
  Live (heap t) /\ Published (heap t).
Proof.
  intros Site Args Call.
  exact (preserve k stamp d n (heap s) vs (heap t)
    (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ Site)
    (AguaLPendingTempListScratchIwParam.as_run _ _ _ _ _ _ Call)).
Qed.
End Loaded.
End AguaLPendingRuleIndex.
Print Assumptions ConLeche.AguaLPendingRuleIndex.AguaLPendingRuleIndex.code
  ConLeche.AguaLPendingRuleIndex.AguaLPendingRuleIndex.stack_safe
  ConLeche.AguaLPendingRuleIndex.AguaLPendingRuleIndex.start
  ConLeche.AguaLPendingRuleIndex.AguaLPendingRuleIndex.advance
  ConLeche.AguaLPendingRuleIndex.AguaLPendingRuleIndex.read
  ConLeche.AguaLPendingRuleIndex.AguaLPendingRuleIndex.store
  ConLeche.AguaLPendingRuleIndex.AguaLPendingRuleIndex.lift
  ConLeche.AguaLPendingRuleIndex.AguaLPendingRuleIndex.walk
  ConLeche.AguaLPendingRuleIndex.AguaLPendingRuleIndex.preserve
  ConLeche.AguaLPendingRuleIndex.AguaLPendingRuleIndex.reached.
