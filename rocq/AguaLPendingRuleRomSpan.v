(** The checked ROM writers can update reserved words without
    shortening the active EREC prefix. Separately, each successful
    rci_rule uses eleven consecutive, nonwrapping addresses. Induction
    on the actual traversal proves the full count fits in a word. *)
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
  AguaLPendingBlockRecord AguaLPendingRuleSum AguaLPendingRuleStored
  AguaLPendingRuleHeaders AguaLPendingRulePublish
  AguaLPendingPinReadLevel AguaLPendingTempListScratchIwParam
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingRuleNested AguaLPendingRuleBasisRom
  AguaLPendingDeclSafe AguaLPendingRomCi AguaLPendingRomCv AguaLPendingRomCaps
  AguaLPendingRomRule AguaLPendingRomVector AguaLPendingRuleRoom
  AguaCheckerSourcePart043 AguaLEnvRec AguaLInlineBody AguaLArenaHandleBitOps.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLPendingRuleHistoryWindow
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleRomSpan.
Local Notation P := AguaCheckerSourceProgram.

Local Notation pool := AguaLEnvRecReadback.active.
Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.
Local Notation initial := AguaLPendingRuleRecursor.initial.
Local Notation reached := AguaLPendingRuleHistoryAllocation.reached.
Local Opaque AguaCheckerSourceProgram W U add sub mul abiFuelM exec invoke run ld64 bound set64 X64Words.eqb.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Lemma bounds fuel src d n m vs t :
  PoolSmall m -> run P fuel "rci_rules_to" [src;d;n] m = Ok (vs,t) ->
  U d + 11 * U n < wordModulus.
Proof.
  revert src d n m vs t. induction fuel as [|k IH];intros src d n m vs t Small Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingRomRule.rules_code
      (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & _);
    [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1385] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty;reduce_body Body.
  - apply X64Words.eqb_spec in Empty. subst n. rewrite zero_unsigned. pose proof (U_range d). lia.
  - rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run P k "rci_rule" [src;d] m) as [[words0 mid]|err] eqn:One;
      reduce_body Body;[|discriminate].
    pose proof (from_run _ _ _ _ _ _ One) as Call.
    pose proof (AguaLPendingRuleRoom.room k src d (State m (localsInit [])) _ _ Small Call) as Safe.
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "rci_rules_to" [hd (W 0) words0;add d (W 11);sub n (W 1)] mid)
      as [[reply final]|err] eqn:More;reduce_body Body;[|discriminate].
    pose proof (IH _ _ _ mid reply final (call_pool _ _ _ _ _ _ _ Call Small) More) as Upper.
    rewrite (AguaLPendingBlockRecord.offset d 11 ltac:(lia) Safe),
      (AguaLPendingBasisWidth.pred _ Empty) in Upper. lia.
Qed.
Lemma exact_product fuel src d n m vs t :
  PoolSmall m -> run P fuel "rci_rules_to" [src;d;n] m = Ok (vs,t) ->
  U (mul (W 11) n) = 11 * U n.
Proof.
  intros Small Run. pose proof (bounds _ _ _ _ _ _ _ Small Run).
  pose proof (U_range d). pose proof (U_range n).
  rewrite mul_unsigned,AguaLPendingRuleNested.eleven. apply Z.mod_small. lia.
Qed.

(** Keep a truncated prefix when later calls fill a region that
    has already been allocated. *)
Definition below m cut := firstn (Z.to_nat cut) (pool m).
Lemma start m cut :
  PoolSmall m -> Keep (below m cut) m.
Proof.
  intro Small. split;[exact Small|]. intros i v Read. unfold below in Read.
  rewrite nth_error_firstn in Read.
  destruct (i <? Z.to_nat cut)%nat;[exact Read|discriminate].
Qed.
Lemma cut_length m cut :
  0 <= cut <= span m -> Z.of_nat (List.length (below m cut)) = cut.
Proof.
  unfold span,below. intro Range. rewrite firstn_length. lia.
Qed.
Lemma present m x :
  U x < span m -> nth_error (pool m) (Z.to_nat (U x)) = Some (readWord m (tier0 136) x).
Proof.
  unfold span,AguaLEnvRecReadback.active. rewrite firstn_length.
  intro Inside. pose proof (U_range x). pose proof (U_range (readWord m (tier0 1) (W 129))).
  apply AguaLEnvRecReadback.present;lia.
Qed.
Lemma cells m cut t :
  0 <= cut <= span m -> Keep (below m cut) t ->
  cut <= span t /\
  forall x, U x < cut -> readWord t (tier0 136) x = readWord m (tier0 136) x.
Proof.
  intros Range [_ Ext].
  assert (End : cut <= span t).
  { pose proof (ext_length _ _ Ext). pose proof (cut_length m cut Range). unfold span. lia. }
  split;[exact End|]. intros x Small.
  assert (Read : nth_error (below m cut) (Z.to_nat (U x)) =
      Some (readWord m (tier0 136) x)).
  { unfold below. rewrite nth_error_firstn.
    rewrite (proj2 (Nat.ltb_lt (Z.to_nat (U x)) (Z.to_nat cut)) ltac:(pose proof (U_range x);lia)).
    apply present. lia. }
  pose proof (Ext _ _ Read) as After.
  rewrite (present t x ltac:(lia)) in After. now injection After.
Qed.

(** The following small grammar is closed under calls for the
    in-place decoder helpers. It tracks only cursor growth and
    therefore also applies when their targets are old reserved slots. *)
Definition driver f := existsb (String.eqb f)
  ["rci_cv";"rci_caps";"rci_name_sl";"rci_names_to";"rci_lvls_to";
    "rom_exprs_to";"rci_rule";"rci_rules_to"].
Definition allowed f n :=
  AguaLPendingDeclSafe.stable f || (driver f ||
    (String.eqb f "erec_alloc" && Nat.eqb n 1)).
Fixpoint legal c :=
  match c with
  | Skip | Assign _ _ | Return _ | Stop _ => true
  | St64 a _ _ => Nat.eqb a 136
  | Seq a b | Ite _ a b => legal a && legal b
  | Call _ f es => allowed f (List.length es)
  | _ => false
  end.
Lemma legal_driver f fd :
  driver f = true -> lookup P f = Some fd -> legal (body fd) = true.
Proof.
  unfold driver. intros Driver Lookup. apply existsb_exists in Driver as (name & Member & Same).
  apply String.eqb_eq in Same. subst f. cbn [In] in Member.
  destruct Member as [Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]]]];subst name.
  - rewrite AguaLPendingRomCv.header_code in Lookup. injection Lookup as Code. subst fd. reflexivity.
  - rewrite AguaLPendingRomCaps.caps_code in Lookup. injection Lookup as Code. subst fd. reflexivity.
  - rewrite AguaLPendingRomCv.slice_code in Lookup. injection Lookup as Code. subst fd. reflexivity.
  - rewrite AguaLPendingRomCv.names_code in Lookup. injection Lookup as Code. subst fd. reflexivity.
  - rewrite AguaLPendingRomVector.levels_code in Lookup. injection Lookup as Code. subst fd. reflexivity.
  - rewrite AguaLPendingRomVector.expr_code in Lookup. injection Lookup as Code. subst fd. reflexivity.
  - rewrite AguaLPendingRuleRoom.rule_code in Lookup. injection Lookup as Code. subst fd. reflexivity.
  - rewrite AguaLPendingRomRule.rules_code in Lookup. injection Lookup as Code. subst fd. reflexivity.
Qed.
Definition grows m t := PoolSmall t /\ span m <= span t.
Lemma trans m t u : grows m t -> grows t u -> grows m u.
Proof. intros [_ A] [End B]. exact (conj End (Z.le_trans _ _ _ A B)). Qed.
Definition sound k := forall c s r t, legal c = true -> PoolSmall (heap s) ->
  exec P k c s = Ok (r,t) -> grows (heap s) (heap t).

Local Transparent invoke.
Lemma entered k f args s vs t :
  sound k -> driver f = true -> PoolSmall (heap s) ->
  invoke P (exec P k) f args s = Ok (vs,t) -> grows (heap s) (heap t).
Proof.
  intros IH Driver Small Run.
  destruct (lookup P f) as [fd|] eqn:Lookup.
  - destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup Run) as (sig & last & Body & _ & Final).
    rewrite Final. exact (IH (body fd) (State (heap s) (localsInit args)) sig last
      (legal_driver _ _ Driver Lookup) Small Body).
  - unfold invoke in Run. rewrite Lookup in Run. discriminate.
Qed.
Local Opaque invoke.
Lemma call k f args s vs t :
  sound k -> allowed f (List.length args) = true -> PoolSmall (heap s) ->
  invoke P (exec P k) f args s = Ok (vs,t) -> grows (heap s) (heap t).
Proof.
  intros IH Safe Small Run. unfold allowed in Safe. apply orb_true_iff in Safe as [Stable|Other].
  - split;[exact (call_pool _ _ _ _ _ _ _ Run Small)|].
    pose proof (AguaLPendingDeclSafe.stable_pool _ _ _ _ _ _ Stable Run) as Eq.
    change (pool (heap t) = pool (heap s)) in Eq. unfold span. rewrite Eq. lia.
  - apply orb_true_iff in Other as [Driver|Alloc].
    + exact (entered _ _ _ _ _ _ IH Driver Small Run).
    + apply andb_true_iff in Alloc as [Name Len]. apply String.eqb_eq in Name. subst f.
      destruct args as [|n [|extra tail]];try discriminate Len.
      split;[exact (call_pool _ _ _ _ _ _ _ Run Small)|].
      destruct (AguaLPendingRuleRecursor.reservation _ _ _ _ _ Small
        (as_run _ _ _ _ _ _ Run)) as [Low High].
      pose proof (U_range n). lia.
Qed.

Lemma step_sound k : sound k -> forall c s r t, legal c = true -> PoolSmall (heap s) ->
  step P (exec P k) c s = Ok (r,t) -> grows (heap s) (heap t).
Proof.
  intros IH c.
  induction c as [|x e|a i e|a i e|c IHc d IHd|test c IHc d IHd|test c IHc|
    |es|xs f es|e|g e|a tier i e|dest di source si n|dest di source si n|
    x source i e classes|a tier i e];
    intros s r t Safe Small Run;cbn [legal] in Safe;try discriminate Safe;cbn [step] in Run.
  - injection Run as Signal Final. subst t. exact (conj Small (Z.le_refl _)).
  - destruct (bind_ok Run) as [v [_ Last]]. injection Last as Signal Final.
    subst t. exact (conj Small (Z.le_refl _)).
  - apply Nat.eqb_eq in Safe. subst a.
    destruct (bind_ok Run) as [j [_ Rest]]. destruct (bind_ok Rest) as [v [_ Last]].
    destruct (bound j (words (heap s) (tier0 136)));[|discriminate].
    injection Last as Signal Final. subst t. cbn [heap setHeap]. split.
    + unfold PoolSmall. rewrite size_set64. exact Small.
    + rewrite AguaLPendingRuleNested.unchanged. lia.
  - apply andb_true_iff in Safe as [C D].
    destruct (bind_ok Run) as [[sig mid] [One Rest]].
    pose proof (IHc s sig mid C Small One) as Kept.
    destruct sig.
    + exact (trans _ _ _ Kept (IHd mid r t D (proj1 Kept) Rest)).
    + injection Rest as Signal Final. subst t. exact Kept.
    + injection Rest as Signal Final. subst t. exact Kept.
  - apply andb_true_iff in Safe as [C D].
    destruct (bind_ok Run) as [yes [_ Branch]]. destruct yes.
    + exact (IHc s r t C Small Branch).
    + exact (IHd s r t D Small Branch).
  - destruct (bind_ok Run) as [vs [_ Last]].
    injection Last as Signal Final. subst t. exact (conj Small (Z.le_refl _)).
  - destruct (bind_ok Run) as [args [Args Rest]].
    destruct (bind_ok Rest) as [[vs mid] [Call Last]].
    injection Last as Signal Final. subst t. rewrite setLocs_heap.
    rewrite <- (@AguaLInlineBody.eval_args_length es s args Args) in Safe.
    exact (call _ _ _ _ _ _ IH Safe Small Call).
  - destruct (bind_ok Run) as [v [_ Impossible]]. discriminate.
Qed.
Theorem all_fuel k : sound k.
Proof.
  induction k as [|k IH];intros c s r t Safe Small Run.
  - rewrite exec_zero in Run. discriminate.
  - rewrite exec_unroll in Run. exact (step_sound k IH c s r t Safe Small Run).
Qed.
Lemma bigger k f args m vs t :
  allowed f (List.length args) = true -> PoolSmall m ->
  run P k f args m = Ok (vs,t) -> PoolSmall t /\ span m <= span t.
Proof.
  intros Safe Small Run.
  exact (call k f args (State m (localsInit [])) vs (State t (localsInit []))
    (all_fuel k) Safe Small (from_run _ _ _ _ _ _ Run)).
Qed.

End AguaLPendingRuleRomSpan.
Print Assumptions ConLeche.AguaLPendingRuleRomSpan.AguaLPendingRuleRomSpan.bounds
  ConLeche.AguaLPendingRuleRomSpan.AguaLPendingRuleRomSpan.exact_product
  ConLeche.AguaLPendingRuleRomSpan.AguaLPendingRuleRomSpan.start
  ConLeche.AguaLPendingRuleRomSpan.AguaLPendingRuleRomSpan.cut_length
  ConLeche.AguaLPendingRuleRomSpan.AguaLPendingRuleRomSpan.present
  ConLeche.AguaLPendingRuleRomSpan.AguaLPendingRuleRomSpan.cells
  ConLeche.AguaLPendingRuleRomSpan.AguaLPendingRuleRomSpan.legal_driver
  ConLeche.AguaLPendingRuleRomSpan.AguaLPendingRuleRomSpan.trans
  ConLeche.AguaLPendingRuleRomSpan.AguaLPendingRuleRomSpan.entered
  ConLeche.AguaLPendingRuleRomSpan.AguaLPendingRuleRomSpan.call
  ConLeche.AguaLPendingRuleRomSpan.AguaLPendingRuleRomSpan.step_sound
  ConLeche.AguaLPendingRuleRomSpan.AguaLPendingRuleRomSpan.all_fuel
  ConLeche.AguaLPendingRuleRomSpan.AguaLPendingRuleRomSpan.bigger.
