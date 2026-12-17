(** Follow the actual rules-to traversal and preserve earlier level
    vectors against each later in-place descriptor update. Close the
    ROM headers without any assumptions on decoded widths or origins. *)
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
  AguaCheckerSourcePart043 AguaLPendingRuleRomSpan AguaLPendingRuleRomCi AguaLPendingRuleRomRow.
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
Module AguaLPendingRuleRomResolved.
Local Notation P := AguaCheckerSourceProgram.

Local Notation pool := AguaLEnvRecReadback.active.
Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.
Local Notation initial := AguaLPendingRuleRecursor.initial.
Local Notation reached := AguaLPendingRuleHistoryAllocation.reached.
Local Opaque AguaCheckerSourceProgram W U add sub mul abiFuelM exec invoke run ld64 bound set64 X64Words.eqb.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation Each := AguaLPendingRuleHistoryTables.Each.
Local Notation Placed := (AguaLPendingRuleRomRow.Placed input pins).
Local Notation Live := AguaLPendingRuleBanks.Live.
Local Notation Published := (AguaLPendingRuleRecursor.Published input pins).

Definition Started k src d n m :=
  At "rci_rules_to" k (body AguaCheckerSourceFn1385) (State m (localsInit [src;d;n])).

Lemma paths k src d n m vs mid :
  Started (Datatypes.S k) src d n m -> X64Words.eqb n (W 0) = false ->
  run P k "rci_rule" [src;d] m = Ok (vs,mid) ->
  At "rci_rule" k (body AguaCheckerSourceFn1384) (State m (localsInit [src;d])) /\
  Started k (hd (W 0) vs) (add d (W 11)) (sub n (W 1)) mid.
Proof.
  intros Path More Head.
  unfold Started in Path. cbn [body AguaCheckerSourceFn1385] in Path.
  assert (Guard : step P (exec P k)
    (Ite (Compare AguaL.Eq (Var 2) (Const (W 0))) (Return [Var 0]) Skip)
    (State m (localsInit [src;d;n])) = Ok (Normal,State m (localsInit [src;d;n]))).
  { cbn [step evalC evalCmp evalE bind locals localsInit nth]. rewrite More. reflexivity. }
  pose proof (@Second _ _ _ _ _ _ _ _ _ _ Path Guard) as Calls.
  split.
  - exact (@Descend _ _ _ _ _ _ _ _ _ _ [src;d] _
      (@First _ _ _ _ _ _ _ _ _ Calls) eq_refl AguaLPendingRuleRoom.rule_code).
  - assert (One : step P (exec P k) (Call [0%nat] "rci_rule" [Var 0;Var 1])
      (State m (localsInit [src;d;n])) =
      Ok (Normal,setLocs (State mid (localsInit [src;d;n])) [0%nat] vs)).
    { cbn [step evalArgs evalE bind locals localsInit nth]. rewrite invoke_from_run.
      cbn [heap]. rewrite Head. reflexivity. }
    pose proof (@Second _ _ _ _ _ _ _ _ _ _ Calls One) as Remaining.
    exact (@Descend _ _ _ _ _ _ _ _ _ _
      [hd (W 0) vs;add d (W 11);sub n (W 1)] _
      (@First _ _ _ _ _ _ _ _ _ Remaining) eq_refl AguaLPendingRomRule.rules_code).
Qed.

Theorem walk fuel src d n m vs t cut :
  Started fuel src d n m ->
  run P fuel "rci_rules_to" [src;d;n] m = Ok (vs,t) ->
  U d + 11 * U n = cut -> cut <= span m ->
  Frame m t (U d) cut /\ Each (fun q => Placed t q cut) d n.
Proof.
  revert src d n m vs t. induction fuel as [|k IH];intros src d n m vs t Path Run Size Room;
    destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingRomRule.rules_code
      (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final);
    [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1385 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty;reduce_body Body.
  - injection Body as Signal Done. subst sig last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    split;[apply AguaLPendingRuleHistoryWindow.refl|].
    apply X64Words.eqb_spec in Empty. subst n. intros j Range. rewrite zero_unsigned in Range. lia.
  - rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run P k "rci_rule" [src;d] m) as [[words0 mid]|err] eqn:One;
      reduce_body Body;[|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "rci_rules_to" [hd (W 0) words0;add d (W 11);sub n (W 1)] mid)
      as [[reply final]|err] eqn:More;reduce_body Body;[|discriminate].
    injection Body as Signal Done. subst sig last.
    apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
    pose proof (AguaLPendingBasisWidth.pred _ Empty) as Dec.
    pose proof (U_range (sub n (W 1))). pose proof (limit m).
    pose proof (AguaLPendingBlockRecord.offset d 11 ltac:(lia) ltac:(lia)) as Inc.
    destruct (paths _ _ _ _ _ _ _ Path Empty One) as [Single Again].
    destruct (AguaLPendingRuleRomRow.rule input pins _ _ _ _ _ _ cut
      Single One ltac:(lia) Room) as [Head Row].
    pose proof (proj1 Head) as Growth.
    destruct (IH _ _ _ _ _ _ Again More ltac:(lia) ltac:(lia)) as [Tail Rows].
    split.
    + refine (join m mid final _ _ _ _).
      * eapply widen;[exact Head|lia|lia].
      * eapply widen;[exact Tail|lia|lia].
    + apply (AguaLPendingRuleHistoryTables.prepend (fun q => Placed final q cut) d n (sub n (W 1)) Dec);
        [|exact Rows].
      exact (AguaLPendingRuleRomRow.retain input pins mid final d _ _ cut Tail
        ltac:(lia) ltac:(lia) ltac:(lia) Row).
Qed.

Theorem rows : AguaLPendingRuleRomCi.Rows input pins.
Proof.
  intros k es s src d n replies t Site Args Top Run.
  destruct (walk k src d n (heap s) replies (heap t) (span (heap s))
    (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Site Args AguaLPendingRomRule.rules_code)
    (as_run _ _ _ _ _ _ Run) Top (Z.le_refl _)) as [_ All].
  intros j Index Mode Many. exact (proj2 (All _ Index Many)).
Qed.

Theorem headers : AguaLPendingRuleBasisRom.Headers input pins.
Proof. exact (AguaLPendingRuleRomCi.headers input pins rows). Qed.

Theorem preserve owner k outputs es s args vs t :
  At owner (Datatypes.S k) (Call outputs "env_push" es) s ->
  evalArgs es s = Ok args ->
  invoke P (exec P k) "env_push" args s = Ok (vs,t) ->
  Live (heap s) -> Published (heap s) -> Live (heap t) /\ Published (heap t).
Proof.
  exact (AguaLPendingRuleBasisRom.preserve input pins owner k outputs es s args vs t headers).
Qed.
End Loaded.
End AguaLPendingRuleRomResolved.
Print Assumptions ConLeche.AguaLPendingRuleRomResolved.AguaLPendingRuleRomResolved.paths
  ConLeche.AguaLPendingRuleRomResolved.AguaLPendingRuleRomResolved.walk
  ConLeche.AguaLPendingRuleRomResolved.AguaLPendingRuleRomResolved.rows
  ConLeche.AguaLPendingRuleRomResolved.AguaLPendingRuleRomResolved.headers
  ConLeche.AguaLPendingRuleRomResolved.AguaLPendingRuleRomResolved.preserve.
