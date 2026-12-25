(** Preserve the tag selected by promote_ci for all four non-recursor
    writers. The first newly allocated word is outside each later write
    interval. For a recursor the actual invocation extends its Trace. *)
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
  AguaLPendingRuleCopies AguaLPendingRuleHistories AguaLPendingRuleRecursor AguaLPendingRuleBanks
  AguaLPendingRuleHeaders AguaLPendingRuleIndex AguaLPendingRuleIndexConsts
  AguaLPendingRuleRomSpan AguaLPendingRuleRomCi AguaLPendingRuleStored
  AguaLPendingBasisWidth AguaLPendingTempListScratchIwParam
  AguaLPendingBlockRecord AguaLPendingPinReadLevel
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaCheckerSourcePart014 AguaCheckerSourcePart015
  AguaCheckerSourcePart038 AguaCheckerSourcePart041.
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
Module AguaLPendingRuleIndexListCi.
Local Notation P := AguaCheckerSourceProgram.
Local Notation pool := AguaLEnvRecReadback.active.
Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.
Local Notation initial := AguaLPendingRuleRecursor.initial.
Local Notation reached := AguaLPendingRuleHistoryAllocation.reached.
Local Opaque AguaCheckerSourceProgram W U add sub abiFuelM exec invoke run ld64 bound set64 X64Words.eqb.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Local Notation below := AguaLPendingRuleRomSpan.below.
Local Notation begin_cut := AguaLPendingRuleRomSpan.start.

Lemma tag fuel p m vs t :
  run P fuel "erec_rd1" [p] m = Ok (vs,t) ->
  t = m /\ exists a, vs = [a] /\ ld64 m (tier0 136) p = Ok a.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingRuleRecursor.read_tag_code
    (from_run _ _ _ _ _ _ Run)) as (sig & u & Body & Values & Last).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0476 body] in Body. reduce_body Body.
  destruct (ld64 m (tier0 136) p) as [a|err] eqn:Read;reduce_body Body;[|discriminate].
  injection Body as Signal Done. subst sig u. split;[exact (f_equal heap Last)|].
  exists a. split;[exact Values|first [exact Read|reflexivity]].
Qed.

Lemma store fuel q a m vs t :
  run P fuel "erec_wr1" [q;a] m = Ok (vs,t) ->
  readWord t (tier0 136) q = a.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLEnvPromoteStores.wr1_code
    (from_run _ _ _ _ _ _ Run)) as (sig & u & Body & _ & Last).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0482 body] in Body. reduce_body Body.
  destruct (bound q (words m (tier0 136))) eqn:Slot;reduce_body Body;[|discriminate].
  injection Body as Signal Done. subst u. apply (f_equal heap) in Last.
  cbn [heap setHeap] in Last. rewrite Last. exact (read_word_here _ _ _ _ Slot).
Qed.

Definition Tagged m q a :=
  PoolSmall m /\ U q < span m /\ readWord m (tier0 136) q = a.

Lemma space m q a j len :
  Tagged m q a -> 1 <= j -> U q + j + len < wordModulus -> U q + j < wordModulus ->
  Room (below m (U q + 1)) (add q (W j)) len.
Proof.
  intros [_ [Low _]] Offset High Short. pose proof (U_range q).
  unfold Room. rewrite AguaLPendingRuleRomSpan.cut_length by lia.
  rewrite add_unsigned,U_W,(Z.mod_small j) by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma retained m q a t :
  Tagged m q a -> Keep (below m (U q + 1)) t -> Tagged t q a.
Proof.
  intros [_ [Inside Tag]] Prior. pose proof (U_range q).
  destruct (AguaLPendingRuleRomSpan.cells m (U q+1) t ltac:(lia) Prior) as [End Cells].
  split;[exact (proj1 Prior)|]. split;[lia|]. rewrite (Cells q ltac:(lia)). exact Tag.
Qed.

Lemma make fuel p size nm q len ty m values t a :
  PoolSmall m -> U p < span m -> ld64 m (tier0 136) p = Ok a ->
  5 <= U size ->
  run P fuel "pci_mk" [p;size;nm;q;len;ty] m = Ok (values,t) ->
  Tagged t (hd (W 0) values) a /\ U (hd (W 0) values) + U size < wordModulus.
Proof.
  intros Small Inside Read Width Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLEnvPromoteRecords.pci_mk_code
    (from_run _ _ _ _ _ _ Run)) as (sig & u & Body & Values & Last).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1241 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "erec_alloc" [size] m)
    as [[base m1]|err] eqn:Alloc;reduce_body Body;[|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "erec_rd1" [p] m1)
    as [[kind m2]|err] eqn:Get;reduce_body Body;[|discriminate].
  destruct (tag _ _ _ _ _ Get) as [Same (b & Shape & Read1)]. subst m2 kind. reduce_body Body.
  destruct (AguaLEnvPromoteKeep.alloc (pool m) k size (State m (localsInit [])) base (State m1 (localsInit []))
    (initial _ Small) (from_run _ _ _ _ _ _ Alloc)) as [K1 Sp].
  pose proof (proj1 (AguaLPendingRuleBanks.read_kept m m1 p a K1 Inside) Read) as Value.
  rewrite Value in Read1. injection Read1 as Eq. subst b.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "erec_wr1" [hd (W 0) base;a] m1)
    as [[tags m3]|err] eqn:Tag;reduce_body Body;[|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "cv_wr" [add (hd (W 0) base) (W 1);nm;q;len;ty] m3)
    as [[writes m4]|err] eqn:Header;reduce_body Body;[|discriminate].
  injection Body as Signal Done. subst sig u values. apply (f_equal heap) in Last.
  cbn [heap setLoc] in Last. subst t. cbn [retVal hd].
  pose proof (proj2 (AguaLPendingRuleRecursor.reservation k m size base m1 Small Alloc)) as Top.
  unfold Room in Sp.
  set (x := hd (W 0) base) in *.
  pose proof (AguaLEnvPromoteStores.erec_wr1 (pool m) k x a (State m1 (localsInit [])) _
    (State m3 (localsInit [])) K1 ltac:(unfold Room;lia) (from_run _ _ _ _ _ _ Tag)) as K3.
  assert (H : Tagged m3 x a).
  { split;[exact (proj1 K3)|]. split;[|exact (store _ _ _ _ _ _ Tag)].
    rewrite (AguaLPendingRuleRecursor.tag_span _ _ _ _ _ _ Tag). lia. }
  split;[|lia]. apply (retained m3 x a m4 H).
  exact (AguaLEnvPromoteStores.cv_wr (below m3 (U x+1)) k _ _ _ _ _
    (State m3 (localsInit [])) writes (State m4 (localsInit []))
    (begin_cut _ _ (proj1 H)) (space m3 x a 1 4 H ltac:(lia) ltac:(lia) ltac:(lia))
    (from_run _ _ _ _ _ _ Header)).
Qed.

Lemma plain fuel f p s values t a :
  PoolSmall (heap s) -> U p < span (heap s) -> ld64 (heap s) (tier0 136) p = Ok a ->
  invoke P (exec P fuel) "pci_plain" [f;p] s = Ok (values,t) ->
  Tagged (heap t) (hd (W 0) values) a.
Proof.
  intros Small Low Read Call. pose proof (initial _ Small) as K0.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLEnvPromoteRecords.pci_plain_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1242 body step evalArgs evalE evalBin bind locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_cv" [f;add p (W 1)] (heap s))
    as [[cv m1]|err] eqn:Run1; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "pci_mk"
    [p;W 5;hd (W 0) cv;
     hd (W 0) (tl cv);hd (W 0) (tl (tl cv));hd (W 0) (tl (tl (tl cv)))] m1)
    as [[base m2]|err] eqn:Run2; reduce_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig u t values. cbn [retVal hd heap setLoc].
  pose proof (cv_keep (pool (heap s)) k _ _ (State (heap s) (localsInit [])) _ _
    K0 (from_run _ _ _ _ _ _ Run1)) as K1.
  pose proof (proj1 (AguaLPendingRuleBanks.read_kept (heap s) m1 p a K1 Low) Read) as Source.
  pose proof (proj1 (kept (heap s) m1 0 0 K1)) as Growth.
  destruct (make k p (W 5) _ _ _ _ m1 base m2 a (proj1 K1) ltac:(lia) Source
    ltac:(rewrite AguaLEnvPromoteRecords.u5;lia) Run2) as [Head Room0].
  exact Head.
Qed.

Lemma ctor fuel f p s values t a :
  PoolSmall (heap s) -> U p < span (heap s) -> ld64 (heap s) (tier0 136) p = Ok a ->
  invoke P (exec P fuel) "pci_ctor" [f;p] s = Ok (values,t) ->
  Tagged (heap t) (hd (W 0) values) a.
Proof.
  intros Small Low Read Call. pose proof (initial _ Small) as K0.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLEnvPromoteRecords.pci_ctor_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1238 body step evalArgs evalE evalBin bind locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_rd2" [add p (W 5)] (heap s))
    as [[fields m1]|err] eqn:Run1; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_cv" [f;add p (W 1)] m1)
    as [[cv m2]|err] eqn:Run2; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "pci_mk"
    [p;W 7;hd (W 0) cv;
     hd (W 0) (tl cv);hd (W 0) (tl (tl cv));hd (W 0) (tl (tl (tl cv)))] m2)
    as [[base m3]|err] eqn:Run3; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_wr2"
    [add (hd (W 0) base) (W 5);hd (W 0) fields;hd (W 0) (tl fields)] m3)
    as [[writes m4]|err] eqn:Run4; reduce_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig u t values. cbn [retVal hd heap setLoc].
  pose proof (preserved (pool (heap s)) k "erec_rd2" _ (State (heap s) (localsInit [])) _ _
    eq_refl K0 (from_run _ _ _ _ _ _ Run1)) as K1.
  pose proof (cv_keep (pool (heap s)) k _ _ (State m1 (localsInit [])) _ _
    K1 (from_run _ _ _ _ _ _ Run2)) as K2.
  pose proof (proj1 (AguaLPendingRuleBanks.read_kept (heap s) m2 p a K2 Low) Read) as Source.
  pose proof (proj1 (kept (heap s) m2 0 0 K2)) as Growth.
  destruct (make k p (W 7) _ _ _ _ m2 base m3 a (proj1 K2) ltac:(lia) Source
    ltac:(rewrite AguaLEnvPromoteRecords.u7;lia) Run3) as [Head Room0].
  rewrite AguaLEnvPromoteRecords.u7 in Room0.
  set (x := hd (W 0) base) in *.
  apply (retained m3 x a m4 Head).
  exact (AguaLEnvPromoteStores.erec_wr2 (below m3 (U x+1)) k _ _ _
    (State m3 (localsInit [])) writes (State m4 (localsInit []))
    (begin_cut _ _ (proj1 Head)) (space m3 x a 5 2 Head ltac:(lia) ltac:(lia) ltac:(lia))
    (from_run _ _ _ _ _ _ Run4)).
Qed.

Lemma defn fuel f p s values t a :
  PoolSmall (heap s) -> U p < span (heap s) -> ld64 (heap s) (tier0 136) p = Ok a ->
  invoke P (exec P fuel) "pci_defn" [f;p] s = Ok (values,t) ->
  Tagged (heap t) (hd (W 0) values) a.
Proof.
  intros Small Low Read Call. pose proof (initial _ Small) as K0.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLEnvPromoteRecords.pci_defn_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1239 body step evalArgs evalE evalBin bind locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_rd3" [add p (W 5)] (heap s))
    as [[fields m1]|err] eqn:Run1; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_cv" [f;add p (W 1)] m1)
    as [[cv m2]|err] eqn:Run2; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_e" [f;hd (W 0) fields] m2)
    as [[es m3]|err] eqn:Run3; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "pci_mk"
    [p;W 8;hd (W 0) cv;
     hd (W 0) (tl cv);hd (W 0) (tl (tl cv));hd (W 0) (tl (tl (tl cv)))] m3)
    as [[base m4]|err] eqn:Run4; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_wr3"
    [add (hd (W 0) base) (W 5);hd (W 0) es;hd (W 0) (tl fields);
     hd (W 0) (tl (tl fields))] m4)
    as [[writes m5]|err] eqn:Run5; reduce_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig u t values. cbn [retVal hd heap setLoc].
  pose proof (preserved (pool (heap s)) k "erec_rd3" _ (State (heap s) (localsInit [])) _ _
    eq_refl K0 (from_run _ _ _ _ _ _ Run1)) as K1.
  pose proof (cv_keep (pool (heap s)) k _ _ (State m1 (localsInit [])) _ _
    K1 (from_run _ _ _ _ _ _ Run2)) as K2.
  pose proof (preserved (pool (heap s)) k "promote_e" _ (State m2 (localsInit [])) _ _
    eq_refl K2 (from_run _ _ _ _ _ _ Run3)) as K3.
  pose proof (proj1 (AguaLPendingRuleBanks.read_kept (heap s) m3 p a K3 Low) Read) as Source.
  pose proof (proj1 (kept (heap s) m3 0 0 K3)) as Growth.
  destruct (make k p (W 8) _ _ _ _ m3 base m4 a (proj1 K3) ltac:(lia) Source
    ltac:(rewrite AguaLEnvPromoteRecords.u8;lia) Run4) as [Head Room0].
  rewrite AguaLEnvPromoteRecords.u8 in Room0.
  set (x := hd (W 0) base) in *.
  apply (retained m4 x a m5 Head).
  exact (AguaLEnvPromoteStores.erec_wr3 (below m4 (U x+1)) k _ _ _ _
    (State m4 (localsInit [])) writes (State m5 (localsInit []))
    (begin_cut _ _ (proj1 Head)) (space m4 x a 5 3 Head ltac:(lia) ltac:(lia) ltac:(lia))
    (from_run _ _ _ _ _ _ Run5)).
Qed.

Lemma ind fuel f p s values t a :
  PoolSmall (heap s) -> U p < span (heap s) -> ld64 (heap s) (tier0 136) p = Ok a ->
  invoke P (exec P fuel) "pci_ind" [f;p] s = Ok (values,t) ->
  Tagged (heap t) (hd (W 0) values) a.
Proof.
  intros Small Low Read Call. pose proof (initial _ Small) as K0.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLEnvPromoteRecords.pci_ind_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1240 body step evalArgs evalE evalBin bind locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_cv" [f;add p (W 1)] (heap s))
    as [[cv m1]|err] eqn:Run1; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "pci_mk"
    [p;W 20;hd (W 0) cv;
     hd (W 0) (tl cv);hd (W 0) (tl (tl cv));hd (W 0) (tl (tl (tl cv)))] m1)
    as [[base m2]|err] eqn:Run2; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_caps"
    [f;add p (W 5);add (hd (W 0) base) (W 5)] m2)
    as [[writes m3]|err] eqn:Run3; reduce_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig u t values. cbn [retVal hd heap setLoc].
  pose proof (cv_keep (pool (heap s)) k _ _ (State (heap s) (localsInit [])) _ _
    K0 (from_run _ _ _ _ _ _ Run1)) as K1.
  pose proof (proj1 (AguaLPendingRuleBanks.read_kept (heap s) m1 p a K1 Low) Read) as Source.
  pose proof (proj1 (kept (heap s) m1 0 0 K1)) as Growth.
  destruct (make k p (W 20) _ _ _ _ m1 base m2 a (proj1 K1) ltac:(lia) Source
    ltac:(rewrite AguaLEnvPromoteRecords.u20;lia) Run2) as [Head Room0].
  rewrite AguaLEnvPromoteRecords.u20 in Room0.
  set (x := hd (W 0) base) in *.
  apply (retained m2 x a m3 Head).
  exact (AguaLEnvPromoteRecords.promote_caps (below m2 (U x+1)) k _ _ _
    (State m2 (localsInit [])) writes (State m3 (localsInit []))
    (begin_cut _ _ (proj1 Head)) (space m2 x a 5 15 Head ltac:(lia) ltac:(lia) ltac:(lia))
    (from_run _ _ _ _ _ _ Run3)).
Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation Fits := (AguaLPendingRuleHeaders.Fits input pins).
Local Notation Entered := (AguaLPendingRuleRecursor.Entered input pins).

Lemma ordinary fuel f p m vs t a :
  PoolSmall m -> U p < span m -> ld64 m (tier0 136) p = Ok a -> a <> W 5 ->
  run P fuel "promote_ci" [f;p] m = Ok (vs,t) ->
  Tagged t (hd (W 0) vs) a.
Proof.
  intros Small Low Read NotRec Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingRuleRecursor.ci_code
    (from_run _ _ _ _ _ _ Run)) as (sig & u & Body & Values & Last).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1336 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "erec_rd1" [p] m) as [[xs saved]|err] eqn:Get;
    reduce_body Body;[|discriminate].
  destruct (tag _ _ _ _ _ Get) as [Same (b & Shape & Read0)].
  rewrite Read in Read0. injection Read0 as Eq. subst saved xs b. reduce_body Body.
  apply X64Words.eqb_false in NotRec.
  destruct (X64Words.eqb a (W 0));reduce_body Body.
  2: destruct (X64Words.eqb a (W 2));reduce_body Body.
  3: destruct (X64Words.eqb a (W 1));reduce_body Body.
  4: destruct (X64Words.eqb a (W 3));reduce_body Body.
  5: destruct (X64Words.eqb a (W 4));reduce_body Body.
  6: rewrite NotRec in Body;reduce_body Body;discriminate.
  - rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "pci_plain" [f;p] m) as [[ys final]|err] eqn:Call;
      reduce_body Body;[|discriminate].
    injection Body as Signal Done. subst sig u vs.
    apply (f_equal heap) in Last. cbn [heap setLoc] in Last. subst t.
    exact (plain k f p (State m (localsInit [])) ys (State final (localsInit [])) a
      Small Low Read (from_run _ _ _ _ _ _ Call)).
  - rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "pci_plain" [f;p] m) as [[ys final]|err] eqn:Call;
      reduce_body Body;[|discriminate].
    injection Body as Signal Done. subst sig u vs.
    apply (f_equal heap) in Last. cbn [heap setLoc] in Last. subst t.
    exact (plain k f p (State m (localsInit [])) ys (State final (localsInit [])) a
      Small Low Read (from_run _ _ _ _ _ _ Call)).
  - rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "pci_defn" [f;p] m) as [[ys final]|err] eqn:Call;
      reduce_body Body;[|discriminate].
    injection Body as Signal Done. subst sig u vs.
    apply (f_equal heap) in Last. cbn [heap setLoc] in Last. subst t.
    exact (defn k f p (State m (localsInit [])) ys (State final (localsInit [])) a
      Small Low Read (from_run _ _ _ _ _ _ Call)).
  - rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "pci_ind" [f;p] m) as [[ys final]|err] eqn:Call;
      reduce_body Body;[|discriminate].
    injection Body as Signal Done. subst sig u vs.
    apply (f_equal heap) in Last. cbn [heap setLoc] in Last. subst t.
    exact (ind k f p (State m (localsInit [])) ys (State final (localsInit [])) a
      Small Low Read (from_run _ _ _ _ _ _ Call)).
  - rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "pci_ctor" [f;p] m) as [[ys final]|err] eqn:Call;
      reduce_body Body;[|discriminate].
    injection Body as Signal Done. subst sig u vs.
    apply (f_equal heap) in Last. cbn [heap setLoc] in Last. subst t.
    exact (ctor k f p (State m (localsInit [])) ys (State final (localsInit [])) a
      Small Low Read (from_run _ _ _ _ _ _ Call)).
Qed.

Theorem promoted fuel f p m vs t :
  Entered fuel f p m -> Fits m p ->
  run P fuel "promote_ci" [f;p] m = Ok (vs,t) ->
  Fits t (hd (W 0) vs).
Proof.
  intros Path [Low History] Run.
  set (a := readWord m (tier0 136) p).
  pose proof (AguaLPendingRuleCopies.allocated_word m p a Low eq_refl) as Read.
  destruct (X64Words.eqb a (W 5)) eqn:Test.
  - apply X64Words.eqb_spec in Test. rewrite Test in Read.
    pose proof (AguaLPendingRuleRecursor.PromoteCI input pins fuel f p m vs t
      (History Read) Path Run Read) as Trace.
    pose proof (proj1 (AguaLPendingRuleRecursor.traced input pins _ _ Trace)) as Room.
    split;[lia|intros _;exact Trace].
  - apply X64Words.eqb_false in Test.
    destruct (ordinary fuel f p m vs t a (reached input pins _ _ _ _ Path)
      Low Read Test Run) as [_ [Room Tag]].
    exact (AguaLPendingRuleHeaders.other input pins t (hd (W 0) vs) a Room Tag Test).
Qed.
End Loaded.
End AguaLPendingRuleIndexListCi.
Print Assumptions ConLeche.AguaLPendingRuleIndexListCi.AguaLPendingRuleIndexListCi.tag
  ConLeche.AguaLPendingRuleIndexListCi.AguaLPendingRuleIndexListCi.store
  ConLeche.AguaLPendingRuleIndexListCi.AguaLPendingRuleIndexListCi.space
  ConLeche.AguaLPendingRuleIndexListCi.AguaLPendingRuleIndexListCi.retained
  ConLeche.AguaLPendingRuleIndexListCi.AguaLPendingRuleIndexListCi.make
  ConLeche.AguaLPendingRuleIndexListCi.AguaLPendingRuleIndexListCi.plain
  ConLeche.AguaLPendingRuleIndexListCi.AguaLPendingRuleIndexListCi.ctor
  ConLeche.AguaLPendingRuleIndexListCi.AguaLPendingRuleIndexListCi.defn
  ConLeche.AguaLPendingRuleIndexListCi.AguaLPendingRuleIndexListCi.ind
  ConLeche.AguaLPendingRuleIndexListCi.AguaLPendingRuleIndexListCi.ordinary
  ConLeche.AguaLPendingRuleIndexListCi.AguaLPendingRuleIndexListCi.promoted.
