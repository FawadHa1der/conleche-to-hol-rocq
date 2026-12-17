(** Follow the generated pci_rec producer. Its own successful
    allocations determine the record and table bounds. The recursive
    level-vector histories are required only for the incoming nonempty
    table. An empty incoming table may carry an arbitrary pointer.
    Later selection is conditional on a live published recursor and
    preservation of its initialized EREC prefix. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLErecStoredFields AguaLErecPreserved AguaLEnvRecReadback
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLEnvPromoteStores
  AguaLEnvPromoteRecords AguaLEnvPromoteRules AguaCheckerErecAlloc
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempRuleRows AguaLPendingTempRuleLookup AguaLPendingRuleStartHistory
  AguaLPendingRuleHistories AguaLPendingRuleStartFill AguaLPendingTempListScratchIwParam
  AguaCheckerSourcePart011 AguaCheckerSourcePart014
  AguaCheckerSourcePart015 AguaCheckerSourcePart038 AguaCheckerSourcePart041 AguaCheckerSourcePart042
  AguaCheckerSourcePart043.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingRuleStartHistory AguaLPendingRuleHistoryWindow.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleRecursor.
Local Notation P := AguaCheckerSourceProgram.

Lemma read_code : lookup P "erec_rd4" = Some AguaCheckerSourceFn0479.
Proof. reflexivity. Qed.

Lemma read_tag_code : lookup P "erec_rd1" = Some AguaCheckerSourceFn0476.
Proof. reflexivity. Qed.
Lemma ci_code : lookup P "promote_ci" = Some AguaCheckerSourceFn1336.
Proof. reflexivity. Qed.
Lemma tags : X64Words.eqb (W 5) (W 0) = false /\
  X64Words.eqb (W 5) (W 2) = false /\ X64Words.eqb (W 5) (W 1) = false /\
  X64Words.eqb (W 5) (W 3) = false /\ X64Words.eqb (W 5) (W 4) = false.
Proof. repeat split; reflexivity. Qed.
Local Notation pool := AguaLEnvRecReadback.active.
Local Notation Each := AguaLPendingRuleHistoryTables.Each.
Local Opaque AguaCheckerSourceProgram W U abiFuelM add sub mul X64Words.eqb ld64 bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Lemma initial m : PoolSmall m -> Keep (pool m) m.
Proof. intro Small. split;[exact Small|intros i v At0;exact At0]. Qed.

Lemma reservation k m n values t :
  PoolSmall m -> run P k "erec_alloc" [n] m = Ok (values,t) ->
  span m <= U (hd (W 0) values) /\
  span t = U (hd (W 0) values) + U n.
Proof.
  intros Small Run.
  destruct (checker_erec_alloc_meaning k (State m (localsInit [])) n values (State t (localsInit [])) Small
    (from_run _ _ _ _ _ _ Run)) as [_ (base & Reply & Base & _ & Room & Top & Words & _)].
  subst values. cbn [heap] in Base,Room,Top,Words. cbn [hd]. split.
  - rewrite Base. exact (proj1 (limit m)).
  - unfold span,AguaLEnvRecReadback.active. rewrite firstn_length,Top,Words.
    pose proof (U_range base). pose proof (U_range n). lia.
Qed.

Lemma read fuel m p values t :
  run P fuel "erec_rd4" [add p (W 5)] m = Ok (values,t) ->
  t = m /\ exists a b,
    values = [a;b;cell m p 7;cell m p 8].
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ read_code (from_run _ _ _ _ _ _ Run))
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0479 body] in Body. reduce_body Body.
  destruct (ld64 m (tier0 136) (add p (W 5))) as [a|err];
    reduce_body Body;[|discriminate].
  destruct (ld64 m (tier0 136) (add (add p (W 5)) (W 1))) as [b|err];
    reduce_body Body;[|discriminate].
  destruct (ld64 m (tier0 136) (add (add p (W 5)) (W 2))) as [base|err] eqn:B;
    reduce_body Body;[|discriminate].
  destruct (ld64 m (tier0 136) (add (add p (W 5)) (W 3))) as [count|err] eqn:C;
    reduce_body Body;[|discriminate].
  injection Body as Signal Done. subst sig u values.
  split; [exact (f_equal heap Last)|]. exists a,b. unfold cell.
  rewrite add_assoc,add_word_constants in B.
  rewrite add_assoc,add_word_constants in C.
  change (ld64 m (tier0 136) (add p (W 7)) = Ok base) in B.
  change (ld64 m (tier0 136) (add p (W 8)) = Ok count) in C.
  rewrite (front_id_ld64 _ _ _ _ B),(front_id_ld64 _ _ _ _ C). reflexivity.
Qed.

(** Recover the cursor after writes and the actual columns queried by
    TempRuleRows. The offsets are the last two of the four writes. *)
Local Ltac stores fuel code Run :=
  let sig := fresh "sig" in let last := fresh "last" in
  let Body := fresh "Body" in let Final := fresh "Final" in
  let Memory := fresh "Memory" in
  destruct (@invoke_body _ _ _ _ _ _ _ _ code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final);
  destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate|];
  rewrite exec_unroll in Body;
  cbn [AguaCheckerSourceFn0482 AguaCheckerSourceFn0381 AguaCheckerSourceFn0485
    body step evalArgs evalE evalBin bind locals localsInit nth heap] in Body;
  repeat match type of Body with
  | context [if bound ?address ?array then _ else _] =>
      let Slot := fresh "Slot" in
      destruct (bound address array) eqn:Slot; reduce_body Body; [|discriminate]
  end;
  injection Body as Signal StateEq; subst sig last;
  pose proof (f_equal heap Final) as Memory;
  cbn [heap setHeap] in Memory; rewrite Memory.
Local Ltac same_span :=
  unfold span,AguaLEnvRecReadback.active;
  rewrite !firstn_length;
  repeat rewrite read_word_set64_other by discriminate;
  repeat rewrite size_set64; reflexivity.

Lemma tag_span fuel m q kind values t :
  run P fuel "erec_wr1" [q;kind] m = Ok (values,t) -> span t = span m.
Proof. intro Run. stores fuel AguaLEnvPromoteStores.wr1_code Run. same_span. Qed.
Lemma header_span fuel m q a b c d values t :
  run P fuel "cv_wr" [q;a;b;c;d] m = Ok (values,t) -> span t = span m.
Proof. intro Run. stores fuel AguaLEnvPromoteStores.cv_code Run. same_span. Qed.
Lemma table_fields fuel m p a b q n values t :
  U p + 9 < wordModulus ->
  run P fuel "erec_wr4" [add p (W 5);a;b;q;n] m = Ok (values,t) ->
  span t = span m /\ cell t p 7 = q /\ cell t p 8 = n.
Proof.
  intros Short Run.
  assert (A2 : add (add p (W 5)) (W 2) = add p (W 7))
    by (rewrite add_assoc,add_word_constants;reflexivity).
  assert (A3 : add (add p (W 5)) (W 3) = add p (W 8))
    by (rewrite add_assoc,add_word_constants;reflexivity).
  assert (Apart : add (add p (W 5)) (W 3) <> add (add p (W 5)) (W 2)).
  { rewrite A2,A3. intro Same. apply (f_equal U) in Same.
    rewrite (AguaLErecStoredFields.address p 9 8 ltac:(lia) Short),
      (AguaLErecStoredFields.address p 9 7 ltac:(lia) Short) in Same. lia. }
  stores fuel AguaLEnvPromoteStores.wr4_code Run.
  split; [same_span|]. unfold cell. rewrite <- A2, <- A3. split.
  - rewrite read_word_set64_index by exact Apart. apply read_word_here. assumption.
  - apply read_word_here. assumption.
Qed.

Lemma make fuel p nm q len ty m values t :
  PoolSmall m ->
  run P fuel "pci_mk" [p;W 9;nm;q;len;ty] m = Ok (values,t) ->
  span t = U (hd (W 0) values) + 9.
Proof.
  intros Small Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLEnvPromoteRecords.pci_mk_code
    (from_run _ _ _ _ _ _ Run)) as (sig & u & Body & Values & Last).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1241 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "erec_alloc" [W 9] m)
    as [[base m1]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "erec_rd1" [p] m1)
    as [[kind m2]|err] eqn:Read; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "erec_wr1" [hd (W 0) base;hd (W 0) kind] m2)
    as [[tags m3]|err] eqn:Tag; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "cv_wr" [add (hd (W 0) base) (W 1);nm;q;len;ty] m3)
    as [[writes m4]|err] eqn:Header; reduce_body Body; [|discriminate].
  injection Body as Signal Done. subst sig u values.
  pose proof (f_equal heap Last) as End. cbn [heap setLoc] in End. subst t.
  destruct (stable_call k "erec_rd1" [p] (State m1 (localsInit [])) kind (State m2 (localsInit []))
    eq_refl (from_run _ _ _ _ _ _ Read)) as [Words Top]. cbn [heap] in Words,Top.
  assert (Same : span m2 = span m1).
  { unfold span,AguaLEnvRecReadback.active. now rewrite Words,Top. }
  rewrite (header_span _ _ _ _ _ _ _ _ _ Header), (tag_span _ _ _ _ _ _ Tag), Same,
    (proj2 (reservation _ _ _ _ _ Small Alloc)), AguaLEnvPromoteRecords.u9.
  reflexivity.
Qed.

Lemma reserve fuel p a b len m values t :
  PoolSmall m -> span m = U p + 9 ->
  run P fuel "rec_block" [add p (W 5);a;b;len] m = Ok (values,t) ->
  span m <= U (hd (W 0) values) /\
  span t = U (hd (W 0) values) + 11 * U len /\
  cell t p 7 = hd (W 0) values /\ cell t p 8 = len.
Proof.
  intros Small Span Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLEnvPromoteRules.block_code
    (from_run _ _ _ _ _ _ Run)) as (sig & u & Body & Values & Last).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1393 body] in Body. reduce_body Body.
  destruct (U (W 1152921504606846976) <=? U len) eqn:Guard;
    reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "erec_alloc" [mul (W 11) len] m)
    as [[bases reserved]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "erec_wr4" [add p (W 5);a;b;hd (W 0) bases;len] reserved)
    as [[writes final]|err] eqn:Write; reduce_body Body; [|discriminate].
  injection Body as Signal Done. subst sig u values.
  pose proof (f_equal heap Last) as End. cbn [heap setLoc] in End. subst t.
  apply Z.leb_gt in Guard.
  rewrite U_W,Z.mod_small in Guard by (unfold wordModulus;lia).
  assert (Size : U (mul (W 11) len) = 11 * U len).
  { rewrite mul_unsigned,U_W. change ((11 * U len) mod wordModulus = 11 * U len).
    apply Z.mod_small. pose proof (U_range len). unfold wordModulus. lia. }
  destruct (reservation _ _ _ _ _ Small Alloc) as [Lower Length].
  destruct (table_fields k reserved p _ _ _ _ _ _
    ltac:(pose proof (limit m);lia) Write) as (EndSpan & Base & Count).
  rewrite Size in Length. split; [exact Lower|]. split.
  - rewrite EndSpan,Length. reflexivity.
  - exact (conj Base Count).
Qed.

Definition cv_args p cv :=
  [p;W 9;hd (W 0) cv;hd (W 0) (tl cv);hd (W 0) (tl (tl cv));
    hd (W 0) (tl (tl (tl cv)))].
Definition Prepared m t p q len :=
  Keep (pool m) t /\ span m <= U p /\ U p + 9 <= U q /\
  span t = U q + 11 * U len /\ cell t p 7 = q /\ cell t p 8 = len.

Lemma prepare k depth p m cv m1 base m2 a b len block t :
  PoolSmall m ->
  run P k "promote_cv" [depth;add p (W 1)] m = Ok (cv,m1) ->
  run P k "pci_mk" (cv_args p cv) m1 = Ok (base,m2) ->
  run P k "rec_block" [add (hd (W 0) base) (W 5);a;b;len] m2 = Ok (block,t) ->
  Prepared m t (hd (W 0) base) (hd (W 0) block) len.
Proof.
  intros Small CV Make Block.
  pose proof (cv_keep (pool m) k _ _ (State m (localsInit [])) cv (State m1 (localsInit []))
    (initial m Small) (from_run _ _ _ _ _ _ CV)) as KeptCV.
  unfold cv_args in Make.
  destruct (AguaLEnvPromoteRecords.pci_mk (pool m) k p (W 9) _ _ _ _
    (State m1 (localsInit [])) base (State m2 (localsInit [])) KeptCV ltac:(rewrite AguaLEnvPromoteRecords.u9;lia)
    (from_run _ _ _ _ _ _ Make)) as [KeptRecord Space].
  rewrite AguaLEnvPromoteRecords.u9 in Space.
  pose proof (make k p _ _ _ _ m1 _ _ (proj1 KeptCV) Make) as EndRecord.
  assert (Tail : Room (pool m) (add (hd (W 0) base) (W 5)) 4).
  { apply (offset _ _ _ 5 4 Space);lia. }
  pose proof (proj1 (AguaLEnvPromoteRules.rec_block (pool m) k _ _ _ _
    (State m2 (localsInit [])) block (State t (localsInit [])) KeptRecord Tail (from_run _ _ _ _ _ _ Block))) as KeptAll.
  destruct (reserve k (hd (W 0) base) _ _ _ _ _ _ (proj1 KeptRecord) EndRecord Block)
    as [Lower Rest].
  unfold Prepared. split;[exact KeptAll|]. split;[exact (proj1 Space)|].
  split;[rewrite <- EndRecord; exact Lower|exact Rest].
Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation Before := (AguaLPendingRuleHistoryTables.Source input pins).

Definition Rules m q n :=
  0 < U n -> U q + 11 * U n <= span m /\ Each (Before m (span m)) q n.
Definition RecordReady m p :=
  U p + 9 <= span m /\ Rules m (cell m p 7) (cell m p 8).

Lemma offset_bound m q n :
  U q + 11 * U n <= span m ->
  forall j, 0 <= j < U n -> U (AguaLPendingRuleHistoryTables.entry q j) + 11 <= span m.
Proof.
  intros Size j Valid. unfold AguaLPendingRuleHistoryTables.entry.
  rewrite (AguaLErecStoredFields.address q (11 * U n) (11*j))
    by (pose proof (limit m);lia). lia.
Qed.
Lemma move_rules m t q n :
  Keep (pool m) t -> U q + 11 * U n <= span m ->
  Each (Before m (span m)) q n -> Each (Before t (span m)) q n.
Proof.
  intros Keep0 Size Rows j Valid.
  exact (AguaLPendingRuleHistoryTables.earlier input pins m t (span m) (span m)
    (span m) (AguaLPendingRuleHistoryTables.entry q j) (kept m t _ _ Keep0) (offset_bound m q n Size j Valid)
    (Z.le_refl _) (Z.le_refl _) (Rows j Valid)).
Qed.
Lemma visible m t p l r :
  Frame m t l r -> U p + 9 <= l -> U p + 9 <= span m ->
  cell t p 7 = cell m p 7 /\ cell t p 8 = cell m p 8.
Proof.
  intros [_ Same] Lower Space.
  assert (Equal : forall j, 0 <= j < 9 -> cell t p j = cell m p j).
  { intros j Index. unfold cell. apply Same.
    all: rewrite (AguaLErecStoredFields.address p 9 j Index)
      by (pose proof (limit m);lia); lia. }
  split;apply Equal;lia.
Qed.
Theorem retained m t p :
  RecordReady m p -> Keep (pool m) t -> RecordReady t p.
Proof.
  intros [Room Source] Keep0.
  pose proof (kept m t (span m) (span m) Keep0) as Frame0.
  pose proof (proj1 Frame0) as Growth.
  destruct (visible _ _ _ _ _ Frame0 Room Room) as [Base Count].
  split; [lia|]. rewrite Base,Count.
  intro Live. destruct (Source Live) as [Size Rows].
  split; [lia|]. intros j Index Mode Many.
  destruct (move_rules _ _ _ _ Keep0 Size Rows j Index Mode Many) as [Bound Origin].
  split; [lia|exact Origin].
Qed.
Lemma filled_table k f src n q m vs t b :
  AguaLPendingRuleHistoryBatch.Started input pins k f src n q m ->
  run P k "promote_rules" [f;src;n;q] m = Ok (vs,t) ->
  b <= U q -> span m = U q + 11 * U n ->
  (0 < U n -> U src + 11 * U n <= b /\ Each (Before m b) src n) ->
  Frame m t (U q) (span m) /\ Rules t q n.
Proof.
  intros Path Run BeforeBlock End Src.
  destruct (Z_lt_ge_dec 0 (U n)) as [Live|Empty].
  - destruct (Src Live) as [Inside Rows].
    destruct (AguaLPendingRuleHistoryBatch.batch input pins k f src n q m vs t b (span m)
      Path Run Inside BeforeBlock ltac:(lia) (Z.le_refl _) Rows) as [Changed New].
    split.
    + rewrite End. exact Changed.
    + intro Many. split; [pose proof (proj1 Changed);lia|].
      intros j Index. exact (AguaLPendingRuleHistoryTables.reusable input pins t (span t)
        _ _ (Z.le_refl _) (New j Index)).
  - pose proof (U_range n) as Range.
    assert (Small : PoolSmall m).
    { exact (AguaLPendingRuleHistoryAllocation.reached input pins _ _ _ _ Path). }
    assert (Free : Room (pool m) q (11 * U n)).
    { unfold Room. change (span m <= U q /\ U q + 11 * U n < wordModulus).
      pose proof (limit m). split;lia. }
    split; [|intro Many;lia].
    apply kept. exact (AguaLEnvPromoteRules.rules (pool m) k f src n q (State m (localsInit [])) vs
      (State t (localsInit [])) (initial m Small) Free (from_run _ _ _ _ _ _ Run)).
Qed.

Lemma publish k f src n q m p reserved vs t :
  Prepared m reserved p q n -> Rules m src n ->
  AguaLPendingRuleHistoryBatch.Started input pins k f src n q reserved ->
  run P k "promote_rules" [f;src;n;q] reserved = Ok (vs,t) ->
  RecordReady t p.
Proof.
  intros (Keep0 & StartRecord & TableStart & End & Base & Count) Source Path Run.
  assert (Moved : 0 < U n ->
    U src + 11 * U n <= span m /\ Each (Before reserved (span m)) src n).
  { intro Live. destruct (Source Live) as [Size Rows].
    exact (conj Size (move_rules _ _ _ _ Keep0 Size Rows)). }
  destruct (filled_table k f src n q reserved vs t (span m) Path Run ltac:(lia) End Moved)
    as [Growth New].
  pose proof (U_range n). pose proof (proj1 Growth).
  destruct (visible reserved t p _ _ Growth TableStart ltac:(lia)) as [Base' Count'].
  split; [lia|]. rewrite Base',Count',Base,Count. exact New.
Qed.

Definition Started k f p m :=
  At "pci_rec" k (body AguaCheckerSourceFn1243) (State m (localsInit [f;p])).
Lemma follow k outputs name args rest s actual replies t :
  At "pci_rec" (Datatypes.S k) (Seq (Call outputs name args) rest) s ->
  evalArgs args s = Ok actual ->
  run P k name actual (heap s) = Ok (replies,t) ->
  At "pci_rec" (Datatypes.S k) rest (setLocs (State t (locals s)) outputs replies).
Proof.
  intros Path Args Run.
  refine (@Second _ _ _ _ _ _ _ _ _ _ Path _).
  cbn [step]. rewrite Args. cbn [bind]. rewrite invoke_from_run,Run. reflexivity.
Qed.
Lemma descend k f p m a b src n cv m1 base m2 block m3 :
  Started (Datatypes.S k) f p m ->
  run P k "erec_rd4" [add p (W 5)] m = Ok ([a;b;src;n],m) ->
  run P k "promote_cv" [f;add p (W 1)] m = Ok (cv,m1) ->
  run P k "pci_mk" (cv_args p cv) m1 = Ok (base,m2) ->
  run P k "rec_block" [add (hd (W 0) base) (W 5);a;b;n] m2 = Ok (block,m3) ->
  AguaLPendingRuleHistoryBatch.Started input pins k f src n (hd (W 0) block) m3.
Proof.
  intros Path Read CV Make Block. unfold Started in Path. cbn [body AguaCheckerSourceFn1243] in Path.
  pose proof (follow k _ _ _ _ _ [add p (W 5)] _ _ Path eq_refl Read) as AfterRead.
  pose proof (follow k _ _ _ _ _ [f;add p (W 1)] _ _ AfterRead eq_refl CV) as AfterCV.
  pose proof (follow k _ _ _ _ _ (cv_args p cv) _ _ AfterCV eq_refl Make) as AfterMake.
  pose proof (follow k _ _ _ _ _ [add (hd (W 0) base) (W 5);a;b;n]
    _ _ AfterMake eq_refl Block) as AfterBlock.
  exact (@Descend _ _ _ _ _ _ _ _ _ _ [f;src;n;hd (W 0) block] _
    (@First _ _ _ _ _ _ _ _ _ AfterBlock) eq_refl AguaLEnvPromoteRules.rules_code).
Qed.

Theorem recursor fuel f p m values t :
  Started fuel f p m -> run P fuel "pci_rec" [f;p] m = Ok (values,t) ->
  Rules m (cell m p 7) (cell m p 8) ->
  values = [hd (W 0) values] /\ RecordReady t (hd (W 0) values).
Proof.
  intros Path Run Source.
  assert (Small : PoolSmall m)
    by exact (AguaLPendingRuleHistoryAllocation.reached input pins _ _ _ _ Path).
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLEnvPromoteRecords.pci_rec_code
    (from_run _ _ _ _ _ _ Run)) as (sig & u & Body & Values & Last).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1243 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "erec_rd4" [add p (W 5)] m)
    as [[fields r]|err] eqn:Read; reduce_body Body; [|discriminate].
  destruct (read _ _ _ _ _ Read) as [Same (a & b & Shape)].
  subst r fields. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "promote_cv" [f;add p (W 1)] m)
    as [[cv m1]|err] eqn:CV; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "pci_mk" [p;W 9;hd (W 0) cv;hd (W 0) (tl cv);
      hd (W 0) (tl (tl cv));hd (W 0) (tl (tl (tl cv)))] m1)
    as [[base m2]|err] eqn:Make; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "rec_block" [add (hd (W 0) base) (W 5);a;b;cell m p 8] m2)
    as [[block m3]|err] eqn:Block; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "promote_rules" [f;cell m p 7;cell m p 8;hd (W 0) block] m3)
    as [[writes final]|err] eqn:Fill; reduce_body Body; [|discriminate].
  injection Body as Signal Done. subst sig u values.
  pose proof (f_equal heap Last) as End. cbn [heap setLoc] in End. subst t.
  pose proof (prepare k f p m cv m1 base m2 a b (cell m p 8) block m3
    Small CV Make Block) as Ready.
  pose proof (descend k f p m a b (cell m p 7) (cell m p 8) cv m1 base m2 block m3
    Path Read CV Make Block) as Child.
  split; [reflexivity|].
  exact (publish k f (cell m p 7) (cell m p 8) (hd (W 0) block) m
    (hd (W 0) base) m3 writes final Ready Source Child Fill).
Qed.

(** Connections to live worker selections. The dispatch proof must still
    identify which records are live, and which path installed them. *)
Lemma selected m p q n j :
  RecordReady m p ->
  ld64 m (tier0 136) (add p (W 7)) = Ok q ->
  ld64 m (tier0 136) (add p (W 8)) = Ok n ->
  U j < U n ->
  Original input pins m (AguaLPendingTempRuleLookup.addr q j).
Proof.
  intros [_ Ready] Base Count Index.
  assert (Head : cell m p 7 = q) by exact (front_id_ld64 _ _ _ _ Base).
  assert (Size : cell m p 8 = n) by exact (front_id_ld64 _ _ _ _ Count).
  rewrite Head,Size in Ready.
  destruct (Ready ltac:(pose proof (U_range j);lia)) as [_ Rows].
  exact (AguaLPendingRuleHistoryTables.original input pins m (span m) _
    (AguaLPendingRuleHistoryTables.selected _ _ _ j Rows Index)).
Qed.
Theorem histories m :
  (forall p, AguaLPendingTempRuleRows.Recursor m p -> RecordReady m p) ->
  Histories input pins m.
Proof.
  intro Records. apply AguaLPendingRuleHistoryWindow.histories.
  intros row (p & q & n & j & Live & Base & Count & Index & Address).
  subst row. exact (selected _ _ _ _ _ (Records _ Live) Base Count Index).
Qed.
Theorem later fuel f p m values t z :
  Started fuel f p m -> run P fuel "pci_rec" [f;p] m = Ok (values,t) ->
  Rules m (cell m p 7) (cell m p 8) -> Keep (pool t) z ->
  RecordReady z (hd (W 0) values).
Proof.
  intros Path Run Source Frame0.
  exact (retained _ _ _ (proj2 (recursor _ _ _ _ _ _ Path Run Source)) Frame0).
Qed.

(** The parent reads tag five and selects the recursor path. *)
Definition Entered k depth p m :=
  At "promote_ci" k (body AguaCheckerSourceFn1336)
    (State m (localsInit [depth;p])).
Definition tagged m depth p :=
  setLocs (State m (localsInit [depth;p])) [2%nat] [W 5].
Lemma tag_read fuel p m vs t :
  ld64 m (tier0 136) p = Ok (W 5) ->
  run P fuel "erec_rd1" [p] m = Ok (vs,t) -> vs = [W 5] /\ t = m.
Proof.
  intros Tag Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ read_tag_code (from_run _ _ _ _ _ _ Run))
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0476 body] in Body. reduce_body Body.
  rewrite Tag in Body. reduce_body Body. injection Body as Signal Done. subst sig u.
  split; [exact Values|exact (f_equal heap Last)].
Qed.
Lemma bypass k test yes next s :
  At "promote_ci" (Datatypes.S k) (Seq (Ite test yes Skip) next) s ->
  evalC test s = Ok false -> At "promote_ci" (Datatypes.S k) next s.
Proof.
  intros Reach0 Test. refine (@Second _ _ _ _ _ _ _ _ _ _ Reach0 _).
  cbn [step]. rewrite Test. reflexivity.
Qed.
Lemma dispatched k f p m :
  Entered (Datatypes.S k) f p m ->
  run P k "erec_rd1" [p] m = Ok ([W 5],m) -> Started k f p m.
Proof.
  intros Path Read. unfold Entered in Path. cbn [AguaCheckerSourceFn1336 body] in Path.
  assert (ToTag : step P (exec P k) (Call [2%nat] "erec_rd1" [Var 1])
    (State m (localsInit [f;p])) = Ok (Normal,tagged m f p)).
  { cbn [step evalArgs evalE bind locals localsInit nth]. rewrite invoke_from_run.
    cbn [heap]. rewrite Read. reflexivity. }
  pose proof (@Second _ _ _ _ _ _ _ _ _ _ Path ToTag) as FirstGuard.
  destruct tags as (A & B & C & D & E).
  pose proof (bypass _ _ _ _ _ FirstGuard
    ltac:(change ((if X64Words.eqb (W 5) (W 0) then Ok true
                   else Ok (X64Words.eqb (W 5) (W 2))) = Ok false);
          rewrite A,B;reflexivity)) as SecondGuard.
  assert (Test : forall tag, X64Words.eqb (W 5) tag = false ->
    evalC (Compare AguaL.Eq (Var 2) (Const tag)) (tagged m f p) = Ok false).
  { intros tag False0. change (Ok (X64Words.eqb (W 5) tag) = Ok false).
    now rewrite False0. }
  pose proof (bypass _ _ _ _ _ SecondGuard (Test _ C)) as ThirdGuard.
  pose proof (bypass _ _ _ _ _ ThirdGuard (Test _ D)) as FourthGuard.
  pose proof (bypass _ _ _ _ _ FourthGuard (Test _ E)) as FinalGuard.
  assert (Take : evalC (Compare AguaL.Eq (Var 2) (Const (W 5))) (tagged m f p) = Ok true).
  { change (Ok (X64Words.eqb (W 5) (W 5)) = Ok true). now rewrite X64Words.eqb_refl. }
  pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ (@First _ _ _ _ _ _ _ _ _ FinalGuard) Take)
    as Chosen.
  exact (@Descend _ _ _ _ _ _ _ _ _ _ [f;p] _ (@First _ _ _ _ _ _ _ _ _ Chosen)
    eq_refl AguaLEnvPromoteRecords.pci_rec_code).
Qed.
Theorem dispatch fuel f p m vs t :
  Entered fuel f p m -> run P fuel "promote_ci" [f;p] m = Ok (vs,t) ->
  ld64 m (tier0 136) p = Ok (W 5) -> Rules m (cell m p 7) (cell m p 8) ->
  RecordReady t (hd (W 0) vs).
Proof.
  intros Path Run Tag Prior.
  destruct (@invoke_body _ _ _ _ _ _ _ _ ci_code (from_run _ _ _ _ _ _ Run))
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1336 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "erec_rd1" [p] m) as [[xs saved]|err] eqn:Read;
    reduce_body Body; [|discriminate].
  destruct (tag_read _ _ _ _ _ Tag Read) as [Reply Same]. subst xs saved. reduce_body Body.
  destruct tags as (A & B & C & D & E).
  rewrite A in Body. reduce_body Body.
  rewrite B in Body. reduce_body Body.
  rewrite C in Body. reduce_body Body.
  rewrite D in Body. reduce_body Body.
  rewrite E in Body. reduce_body Body.
  rewrite X64Words.eqb_refl in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "pci_rec" [f;p] m) as [[ys final]|err] eqn:Rec;
    reduce_body Body; [|discriminate].
  injection Body as Signal Done. subst sig u vs.
  pose proof (f_equal heap Last) as End. cbn [heap setLoc] in End. subst t.
  exact (proj2 (recursor _ _ _ _ _ _ (dispatched _ _ _ _ Path Read) Rec Prior)).
Qed.

(** Record histories start at a physical recursor containing vectors
    traceable to the ROM or nested-rule writer. A promotion step supplies
    neither a history for each promoted vector nor any allocation facts.
    Both are consequences of the executable promotion path. *)
Inductive Leaf : mem -> word -> word -> Prop :=
| FromRom k es s src d n vs t m :
    At "rci_rule" (Datatypes.S k) (Call [0%nat] "rci_lvls_to" es) s ->
    evalArgs es s = Ok [src;d;n] ->
    invoke P (exec P k) "rci_lvls_to" [src;d;n] s = Ok (vs,t) ->
    AguaLPendingRuleStartFill.Same (heap t) m d n -> Leaf m d n
| FromNested k es s src d n t m :
    At "tgt_stored_rules" (Datatypes.S k) (Call [13%nat;14%nat] "er_from_iw" es) s ->
    evalArgs es s = Ok [src;n] ->
    invoke P (exec P k) "er_from_iw" [src;n] s = Ok ([d;n],t) ->
    AguaLPendingRuleStartFill.Same (heap t) m d n -> Leaf m d n.
Lemma leaf m d n : Leaf m d n -> Produced input pins m d n.
Proof.
  intros Origin. destruct Origin as
    [k es s src d n vs t m Site Args Run Same|k es s src d n t m Site Args Run Same].
  - exact (Reuse input pins _ _ _ _ (Rom input pins k es s src d n vs t Site Args Run) Same).
  - exact (Reuse input pins _ _ _ _ (Nested input pins k es s src n d t Site Args Run) Same).
Qed.
Definition Native m p :=
  U p + 9 <= span m /\
  (0 < U (cell m p 8) ->
   U (cell m p 7) + 11 * U (cell m p 8) <= span m /\
   Each (fun row => cell m row 3 <> W 0 -> cell m row 5 <> W 0 ->
     U (cell m row 4) + U (cell m row 5) <= span m /\
     Leaf m (cell m row 4) (cell m row 5)) (cell m p 7) (cell m p 8)).
Lemma native m p : Native m p -> RecordReady m p.
Proof.
  intros [Header Rows]. split; [exact Header|].
  intro Live. destruct (Rows Live) as [Bound All]. split;[exact Bound|].
  intros j Index Mode Many. destruct (All j Index Mode Many) as [Fit Origin].
  exact (conj Fit (leaf _ _ _ Origin)).
Qed.
Inductive Trace : mem -> word -> Prop :=
| Seed m p : Native m p -> Trace m p
| PromoteCI k depth p m vs t :
    Trace m p -> Entered k depth p m ->
    run P k "promote_ci" [depth;p] m = Ok (vs,t) ->
    ld64 m (tier0 136) p = Ok (W 5) ->
    Trace t (hd (W 0) vs)
| Kept m p t :
    Trace m p -> Keep (pool m) t -> Trace t p.
Lemma from_call owner k outputs args s depth p vs t :
  At owner (Datatypes.S k) (Call outputs "promote_ci" args) s ->
  evalArgs args s = Ok [depth;p] ->
  invoke P (exec P k) "promote_ci" [depth;p] s = Ok (vs,t) ->
  ld64 (heap s) (tier0 136) p = Ok (W 5) ->
  Trace (heap s) p -> Trace (heap t) (hd (W 0) vs).
Proof.
  intros Path Args Call Tag Earlier.
  exact (PromoteCI k depth p (heap s) vs (heap t) Earlier
    (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args ci_code)
    (AguaLPendingTempListScratchIwParam.as_run _ _ _ _ _ _ Call) Tag).
Qed.
Lemma empty m p :
  U p + 9 <= span m -> cell m p 8 = W 0 -> Trace m p.
Proof.
  intros Room Zero. apply Seed. split; [exact Room|].
  intro Many. rewrite Zero,zero_unsigned in Many. lia.
Qed.
Theorem traced m p : Trace m p -> RecordReady m p.
Proof.
  intro Prior. induction Prior as
    [m p First|k depth p m vs t Before0 IH Path Run Tag|m p t Earlier IH Later].
  - exact (native _ _ First).
  - exact (dispatch _ _ _ _ _ _ Path Run Tag (proj2 IH)).
  - exact (retained _ _ _ IH Later).
Qed.
Definition Published m :=
  forall p, AguaLPendingTempRuleRows.Recursor m p -> Trace m p.
Theorem published m : Published m -> Histories input pins m.
Proof.
  intros Live. apply histories. intros p Found. exact (traced _ _ (Live _ Found)).
Qed.
End Loaded.

End AguaLPendingRuleRecursor.

(** All non-rule hypotheses of RuleStartResolved.both are unchanged.
    The remaining origin obligation is for live physical records. *)
From ConLeche Require Import X64Words AguaL AguaLIwReset AguaLAbiLayout
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows
  AguaLPendingNameHeaders AguaLPendingParamFlow
  AguaLPendingLocalCalls AguaLPendingDriver AguaLPendingTempRuleRows
  AguaLPendingRuleStartResolved AguaLPendingParamNamesSources AguaLPendingRuleStartHistory.
Import ListNotations X64Words AguaL AguaLIwReset AguaLAbiLayout
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleRecursorResolved.
Local Opaque W U abiFuelM abiWords abiSz Nat.pow invoke exec.
Theorem both input pins m count last j pc v g k s t f base graph :
  Z.of_nat (List.length input) < halfModulus ->
  AguaLPendingDriver.Handoff input pins m count ->
  Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  AguaLPendingNameHeaders.Headers (iwResetMemory (heap s)) ->
  AguaLPendingParamNamesSources.Inputs input pins ->
  AguaLPendingRuleRecursor.Published input pins m ->
  AguaLPendingLocalCalls.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  AguaLPendingLocalCalls.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Small Hand Event Order Seen Effects Sort Name Param Rules.
  exact (AguaLPendingRuleStartResolved.both input pins m count last j pc v g k s t f base graph
    Small Hand Event Order Seen Effects Sort Name Param
    (AguaLPendingRuleRecursor.published input pins m Rules)).
Qed.
End AguaLPendingRuleRecursorResolved.
Print Assumptions ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.read_code
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.read_tag_code
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.ci_code
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.tags
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.initial
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.reservation
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.read
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.tag_span
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.header_span
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.table_fields
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.make
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.reserve
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.prepare
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.offset_bound
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.move_rules
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.visible
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.retained
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.filled_table
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.publish
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.follow
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.descend
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.recursor
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.selected
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.histories
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.later
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.tag_read
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.bypass
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.dispatched
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.dispatch
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.leaf
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.native
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.from_call
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.empty
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.traced
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursor.published
  ConLeche.AguaLPendingRuleRecursor.AguaLPendingRuleRecursorResolved.both.
