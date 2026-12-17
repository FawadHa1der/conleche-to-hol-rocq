(** Concrete rule copies from the array 200 pointer list. Each
    successful iteration reads its actual source, then writes eleven
    words into the newly reserved area. The level cells and the
    remaining source descriptors precede that reservation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLArenaPoolReadback
  AguaLFrontIdGet AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLErecStoredFields AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteKeep
  AguaLPendingRuleStartFill AguaLPendingRuleHistories
  AguaLPendingRuleRecursor AguaLPendingBlockRecord AguaLPendingBlockStores
  AguaLPendingBlockRules AguaLPendingBasisWidth AguaLPendingNameFields
  AguaLPendingNameFrame AguaLEnvPromoteRecords AguaLErecAlloc AguaCheckerErecAlloc
  AguaCheckerSourcePart043 AguaCheckerSourcePart045 AguaCheckerSourcePart046.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLArenaPoolReadback
  AguaLFrontIdGet AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLPendingRuleHistoryWindow.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleCopies.
Local Notation P := AguaCheckerSourceProgram.

Lemma header_code : lookup P "rec_info_rec" = Some AguaCheckerSourceFn1398.
Proof. reflexivity. Qed.
Local Notation Each := AguaLPendingRuleHistoryTables.Each.
Local Notation Banks := AguaLPendingNameFrame.banks.
Local Notation Row := AguaLPendingNameFields.Row.

Lemma checked_word m a i v :
  U i < Z.of_nat (List.length (words m a)) -> readWord m a i = v ->
  ld64 m a i = Ok v.
Proof.
  intros Inside Read. unfold ld64,readWord,getD in *.
  rewrite getZ_word in Read |- *. pose proof (U_range i).
  assert (Have : nth_error (words m a) (Z.to_nat (U i)) <> None).
  { apply nth_error_Some. lia. }
  revert Read. destruct (nth_error (words m a) (Z.to_nat (U i))) as [w|] eqn:At;
    cbn [AguaL.checked].
  - now intros ->.
  - intros _. exfalso. congruence.
Qed.
Lemma allocated_word m p v :
  U p < span m -> readWord m (tier0 136) p = v ->
  ld64 m (tier0 136) p = Ok v.
Proof.
  intro Inside. apply checked_word.
  unfold span,AguaLEnvRecReadback.active in Inside. rewrite firstn_length in Inside. lia.
Qed.

(** Everything before the indicated cursor, all six banks, and the
    pointer list survive. No condition is placed on inactive data. *)
Definition Moved m t cut :=
  span m <= span t /\
  (forall x, U x < cut -> readWord t (tier0 136) x = readWord m (tier0 136) x) /\
  (forall a, a <> 136%nat -> a <> 1%nat -> words t (tier0 a) = words m (tier0 a)).
Lemma same m b : Moved m m b.
Proof. split;[lia|]. split;intros;reflexivity. Qed.
Lemma together m t z a b :
  Moved m t a -> Moved t z b -> a <= b -> Moved m z a.
Proof.
  intros (Grow1 & Early1 & Others1) (Grow2 & Early2 & Others2) Before.
  split;[lia|]. split.
  - intros x Index. rewrite (Early2 x ltac:(lia)). exact (Early1 x Index).
  - intros i D C. rewrite (Others2 i D C). exact (Others1 i D C).
Qed.
Lemma load_earlier m t cut a i :
  Moved m t cut -> a <> 136%nat -> a <> 1%nat ->
  ld64 t (tier0 a) i = ld64 m (tier0 a) i.
Proof. intros [_ [_ Other]] D C. unfold ld64. now rewrite (Other a D C). Qed.
Lemma row_earlier m t cut p : Moved m t cut -> Row t p -> Row m p.
Proof.
  intros Frame0 (a & h & stamp & Bank & Stamp & Live & Ptr).
  assert (Other : a <> 136%nat /\ a <> 1%nat).
  { cbn [AguaLPendingNameFrame.banks In] in Bank. intuition congruence. }
  pose proof (fun i => load_earlier m t cut a i Frame0 (proj1 Other) (proj2 Other)) as Load.
  rewrite Load in Stamp. rewrite Load in Ptr.
  exists a,h,stamp. exact (conj Bank (conj Stamp (conj Live Ptr))).
Qed.
Lemma tag_earlier m t cut p v :
  Moved m t cut -> U p < cut -> U p < span m -> ld64 t (tier0 136) p = Ok v ->
  ld64 m (tier0 136) p = Ok v.
Proof.
  intros [_ [Old _]] Earlier Allocated Read. apply allocated_word;[exact Allocated|].
  rewrite <- (Old p Earlier). exact (front_id_ld64 _ _ _ _ Read).
Qed.

Local Opaque AguaCheckerSourceProgram W U add sub mul X64Words.eqb ld64 bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Lemma store m i v cut :
  cut <= U i -> Moved m (set64 m (tier0 136) i v) cut.
Proof.
  intro Lower. split.
  - unfold span,AguaLEnvRecReadback.active. rewrite !firstn_length,
      read_word_set64_other by discriminate. rewrite size_set64. lia.
  - split.
    + intros x Earlier. apply read_word_set64_index. intro E. subst x. lia.
    + intros a Other _. apply words_set64_other. intro E. apply Other. exact (f_equal arr E).
Qed.
Lemma allocation k m n values t :
  PoolSmall m -> run P k "erec_alloc" [n] m = Ok (values,t) ->
  Moved m t (span m) /\ span m <= U (hd (W 0) values) /\
  span t = U (hd (W 0) values) + U n.
Proof.
  intros Small Run. pose proof (AguaLPendingRuleRecursor.reservation _ _ _ _ _ Small Run)
    as [Low High].
  split; [|exact (conj Low High)]. split;[pose proof (U_range n);lia|].
  destruct (AguaLErecAlloc.execution _ _ _ _ _ _ _ checker_erec_alloc_lookup
    (from_run _ _ _ _ _ _ Run)) as (_ & base & _ & _ & _ & _ & _ & Last).
  cbn [heap] in Last. subst t. unfold AguaLErecAlloc.allocated. split.
  - intros x _. apply read_word_set64_other. discriminate.
  - intros a _ Other. apply words_set64_other. intro E. apply Other. exact (f_equal arr E).
Qed.

(** One proof for all eleven load/store pairs. A successful load
    can observe earlier stores in general. Disjointness here follows
    from the old source interval and the allocator's fresh base. *)
Local Definition point (r i : nat) :=
  match i with
  | O => Var r
  | Datatypes.S _ => Binary BAdd (Var r) (Const (W (Z.of_nat i)))
  end.
Local Fixpoint fields (indices : list nat) :=
  match indices with
  | [] => Return [Const (W 0)]
  | i :: rest => Seq (St64 136 (point 0 i) (Ld64 136 (point 1 i))) (fields rest)
  end.
Local Definition slots := [0%nat;1%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat;8%nat;9%nat;10%nat].
Lemma body_copy : body AguaCheckerSourceFn1471 = fields slots.
Proof. reflexivity. Qed.
Lemma position r i s :
  evalE (point r i) s = Ok (add (locals s r) (W (Z.of_nat i))).
Proof.
  destruct i as [|i]; [change (Ok (locals s r) = Ok (add (locals s r) (W 0)));
    now rewrite add_zero|reflexivity].
Qed.
Local Opaque point.
Lemma moved_cell m t b p j :
  Moved m t b -> U p + 11 <= b -> b < wordModulus -> 0 <= j < 11 ->
  cell t p j = cell m p j.
Proof.
  intros [_ [Cells _]] Before Limit Index. unfold cell. apply Cells.
  rewrite (AguaLErecStoredFields.address p 11 j Index) by lia. lia.
Qed.
Lemma copied k indices s r t :
  Forall (fun i => (i < 11)%nat) indices ->
  U (locals s 1%nat) + 11 <= U (locals s 0%nat) ->
  U (locals s 0%nat) + 11 < wordModulus ->
  step P (exec P k) (fields indices) s = Ok (r,t) ->
  Moved (heap s) (heap t) (U (locals s 0%nat)) /\
  forall j, (j < 11)%nat ->
    cell (heap t) (locals s 0%nat) (Z.of_nat j) =
    if in_dec Nat.eq_dec j indices then cell (heap s) (locals s 1%nat) (Z.of_nat j)
    else cell (heap s) (locals s 0%nat) (Z.of_nat j).
Proof.
  revert s. induction indices as [|i rest IH];intros s Range Before Short Body.
  - cbn [fields step evalArgs evalE bind] in Body.
    injection Body as Signal Last. subst t. split; [apply same|].
    intros j Valid. destruct (in_dec Nat.eq_dec j []) as [Bad|];[contradiction|reflexivity].
  - inversion Range as [|head tail Index Others];subst.
    cbn [fields step evalE bind] in Body. repeat (rewrite position in Body; cbn [bind evalE] in Body).
    destruct (ld64 (heap s) (tier0 136) (add (locals s 1%nat) (W (Z.of_nat i))))
      as [v|err] eqn:Read; cbn [bind] in Body; [|discriminate].
    destruct (bound (add (locals s 0%nat) (W (Z.of_nat i))) (words (heap s) (tier0 136)))
      eqn:Slot; cbn [bind] in Body; [|discriminate].
    pose proof (AguaLErecStoredFields.address (locals s 0%nat) 11 (Z.of_nat i)
      ltac:(lia) Short) as Addr.
    set (mid := set64 (heap s) (tier0 136) (add (locals s 0%nat) (W (Z.of_nat i))) v).
    assert (First : Moved (heap s) mid (U (locals s 0%nat))).
    { unfold mid. apply store. lia. }
    destruct (IH (setHeap s mid) Others Before Short Body) as [After AtCell].
    cbn [heap locals setHeap] in After,AtCell.
    split; [exact (together _ _ _ _ _ First After (Z.le_refl _))|].
    intros j Valid. rewrite (AtCell j Valid).
    destruct (in_dec Nat.eq_dec j rest) as [Later|Later];
      destruct (in_dec Nat.eq_dec j (i::rest)) as [Present|Absent].
    + exact (moved_cell _ _ _ _ (Z.of_nat j) First Before ltac:(lia) ltac:(lia)).
    + exfalso. apply Absent. right. exact Later.
    + destruct Present as [Eq|Bad]; [subst j|contradiction].
      unfold cell,mid. rewrite read_word_here by exact Slot.
      symmetry. exact (front_id_ld64 _ _ _ _ Read).
    + unfold cell,mid. apply read_word_set64_index.
      intro Same. apply (f_equal U) in Same.
      rewrite Addr, (AguaLErecStoredFields.address (locals s 0%nat) 11 (Z.of_nat j)
        ltac:(lia) Short) in Same.
      apply Absent. left. lia.
Qed.
Local Opaque fields.
Lemma copy fuel d p m vs t :
  U p + 11 <= U d -> U d + 11 < wordModulus ->
  run P fuel "rule_copy" [d;p] m = Ok (vs,t) ->
  Moved m t (U d) /\ cell t d 3 = cell m p 3 /\
  cell t d 4 = cell m p 4 /\ cell t d 5 = cell m p 5.
Proof.
  intros Earlier Short Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBlockStores.rule_code
    (from_run _ _ _ _ _ _ Run)) as (sig & u & Body & _ & Last).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite body_copy,exec_unroll in Body.
  assert (Range : Forall (fun i => (i < 11)%nat) slots).
  { unfold slots. repeat constructor;lia. }
  destruct (copied k slots (State m (localsInit [d;p])) sig u Range Earlier Short Body)
    as [Moved0 Cells].
  pose proof (f_equal heap Last) as End. cbn [heap] in End. rewrite End.
  split; [exact Moved0|].
  assert (Present : forall j, (j < 11)%nat -> In j slots ->
      cell (heap u) d (Z.of_nat j) = cell m p (Z.of_nat j)).
  { intros j Small Member. specialize (Cells j Small).
    revert Cells. destruct (in_dec Nat.eq_dec j slots);[exact (fun H => H)|contradiction]. }
  split; [|split].
  - exact (Present 3%nat ltac:(lia) ltac:(cbn [In slots];auto 12)).
  - exact (Present 4%nat ltac:(lia) ltac:(cbn [In slots];auto 12)).
  - exact (Present 5%nat ltac:(lia) ltac:(cbn [In slots];auto 12)).
Qed.

Lemma write_after m t p i v :
  Moved m t (U p) -> U p <= U i ->
  Moved m (set64 t (tier0 136) i v) (U p).
Proof.
  intros Earlier Later. exact (together _ _ _ _ _ Earlier (store t i v _ Later) (Z.le_refl _)).
Qed.
Lemma header fuel cv a b d n m vs t :
  PoolSmall m ->
  run P fuel "rec_info_rec" [cv;a;b;d;n] m = Ok (vs,t) ->
  exists p, vs = [p] /\ Moved m t (span m) /\ U p + 9 <= span t /\
    cell t p 7 = d /\ cell t p 8 = n /\ ld64 t (tier0 136) p = Ok (W 5).
Proof.
  intros Small Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ header_code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & Values & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1398 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "erec_alloc" [W 9] m) as [[bases reserved]|err] eqn:Alloc;
    reduce_body Body;[|discriminate].
  destruct (allocation _ _ _ _ _ Small Alloc) as (Before & Lower & High).
  rewrite AguaLEnvPromoteRecords.u9 in High.
  pose proof (limit reserved) as Capacity.
  repeat match type of Body with
  | context [if bound ?i ?xs then _ else _] =>
      let Slot := fresh "Slot" in
      destruct (bound i xs) eqn:Slot;reduce_body Body;[|discriminate Body]
  | context [ld64 ?state ?array ?i] =>
      let v := fresh "value" in
      destruct (ld64 state array i) as [v|err];reduce_body Body;[|discriminate Body]
  end.
  injection Body as Signal Done. subst sig last vs.
  pose proof (f_equal heap Final) as End. cbn [heap setLoc setHeap] in End.
  assert (Writes : Moved reserved t (U (hd (W 0) bases))).
  { rewrite End.
    repeat (apply write_after;[|first [apply Z.le_refl|
      rewrite AguaLPendingBlockRecord.offset by lia;lia]]).
    apply same. }
  assert (Room : U (hd (W 0) bases) + 9 <= span t) by (pose proof (proj1 Writes);lia).
  exists (hd (W 0) bases). split; [reflexivity|].
  split; [exact (together _ _ _ _ _ Before Writes Lower)|].
  split; [exact Room|]. split; [|split].
  - rewrite End. unfold cell.
    rewrite read_word_set64_index by (apply AguaLPendingBlockRecord.separate;lia).
    apply read_word_here. assumption.
  - rewrite End. unfold cell. apply read_word_here. assumption.
  - apply allocated_word; [lia|]. rewrite End.
    repeat (rewrite read_word_set64_index by (apply AguaLPendingBlockRecord.distinct;lia)).
    apply read_word_here. assumption.
Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation Leaf := (AguaLPendingRuleRecursor.Leaf input pins).
Definition Vector m cut d n := U d + U n <= cut /\ Leaf m d n.
Definition Ready m cut p :=
  cell m p 3 <> W 0 -> cell m p 5 <> W 0 ->
  Vector m cut (cell m p 4) (cell m p 5).
Definition Sources m cut src n :=
  forall j p, 0 <= j < U n ->
    ld64 m (tier0 200) (add src (W j)) = Ok p ->
    U p + 11 <= cut /\ Ready m cut p.
Lemma compose m t z d n :
  AguaLPendingRuleStartFill.Same m t d n -> AguaLPendingRuleStartFill.Same t z d n ->
  AguaLPendingRuleStartFill.Same m z d n.
Proof.
  intros A B j Inside. rewrite (B _ Inside). exact (A _ Inside).
Qed.
Lemma vector m t b cut d n :
  Moved m t b -> cut <= b -> cut < wordModulus ->
  Vector m cut d n -> Vector t cut d n.
Proof.
  intros [_ [Cells _]] Earlier Short [Room Origin]. split; [exact Room|].
  assert (Kept : AguaLPendingRuleStartFill.Same m t d n).
  { intros j Inside. apply Cells. rewrite (AguaLErecStoredFields.address d (U n) j Inside)
      by lia. lia. }
  destruct Origin as [k es s src d n vs u previous Site Args Call Keep0
    |k es s src d n u previous Site Args Call Keep0].
  - exact (AguaLPendingRuleRecursor.FromRom input pins k es s src d n vs u t
      Site Args Call (compose _ _ _ _ _ Keep0 Kept)).
  - exact (AguaLPendingRuleRecursor.FromNested input pins k es s src d n u t
      Site Args Call (compose _ _ _ _ _ Keep0 Kept)).
Qed.
Lemma retain m t p b cut :
  Moved m t b -> U p + 11 <= b -> cut <= b -> b < wordModulus ->
  Ready m cut p -> Ready t cut p.
Proof.
  intros Changes End Before Short Prior.
  pose proof (moved_cell m t b p 3 Changes End Short ltac:(lia)) as Mode.
  pose proof (moved_cell m t b p 4 Changes End Short ltac:(lia)) as Base.
  pose proof (moved_cell m t b p 5 Changes End Short ltac:(lia)) as Length.
  unfold Ready. rewrite Mode,Base,Length. intros Test Many.
  exact (vector _ _ _ _ _ _ Changes Before ltac:(lia) (Prior Test Many)).
Qed.
Lemma sources m t b cut src n :
  Moved m t b -> cut <= b -> b < wordModulus ->
  Sources m cut src n -> Sources t cut src n.
Proof.
  intros Changes Before Short Prior j p Inside Load.
  rewrite (load_earlier _ _ _ 200%nat _ Changes ltac:(discriminate) ltac:(discriminate))
    in Load.
  destruct (Prior _ _ Inside Load) as [End Ready0]. split; [exact End|].
  exact (retain m t p b cut Changes ltac:(lia) Before Short Ready0).
Qed.
Lemma tail m cut src n :
  X64Words.eqb n (W 0) = false -> Sources m cut src n ->
  Sources m cut (add src (W 1)) (sub n (W 1)).
Proof.
  intros More Prior j p Inside Load. pose proof (AguaLPendingBasisWidth.pred _ More).
  rewrite add_assoc,add_word_constants in Load. exact (Prior (1+j) p ltac:(lia) Load).
Qed.

Lemma walk fuel d src n m vs t cut :
  cut <= U d -> U d + 11 * U n < wordModulus ->
  Sources m cut src n ->
  run P fuel "rules_to_erec_go" [d;src;n] m = Ok (vs,t) ->
  Moved m t (U d) /\ Each (Ready t cut) d n.
Proof.
  revert d src n m vs t cut. induction fuel as [|k IH];
    intros d src n m vs t cut Lower Short Inputs Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBlockRules.go_code
      (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final);
      [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1479 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  - injection Body as Signal Done. subst last.
    pose proof (f_equal heap Final) as End. cbn [heap] in End. subst t.
    split;[apply same|]. apply X64Words.eqb_spec in Empty. subst n.
    intros j Index. rewrite zero_unsigned in Index. lia.
  - destruct (ld64 m (tier0 200) src) as [p|err] eqn:Load;reduce_body Body;[|discriminate].
    rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run P k "rule_copy" [d;p] m) as [[rs mid]|err] eqn:One;
      reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "rules_to_erec_go" [add d (W 11);add src (W 1);sub n (W 1)] mid)
      as [[replies final]|err] eqn:Rest; reduce_body Body; [|discriminate].
    injection Body as Signal Done. subst last.
    pose proof (f_equal heap Final) as End. cbn [heap setLoc] in End. subst t.
    pose proof (AguaLPendingBasisWidth.pred n Empty) as Pred.
    pose proof (U_range (sub n (W 1))) as Range.
    pose proof (AguaLPendingRuleHistoryBatch.advance d n ltac:(lia) Short) as Dst.
    destruct (Inputs 0 p ltac:(lia) ltac:(now rewrite add_zero)) as [EndP Source].
    destruct (copy k d p _ _ _ ltac:(lia) ltac:(lia) One) as (Head & Mode & Base & Length).
    assert (Here : Ready mid cut d).
    { unfold Ready. rewrite Mode,Base,Length. intros Live Many.
      exact (vector _ _ _ _ _ _ Head Lower ltac:(lia) (Source Live Many)). }
    pose proof (sources _ _ _ _ _ _ Head Lower ltac:(lia) Inputs) as Earlier.
    destruct (IH (add d (W 11)) (add src (W 1)) (sub n (W 1)) mid replies final cut
      ltac:(lia) ltac:(lia) (tail _ _ _ _ Empty Earlier) Rest)
      as [Later Rows].
    split; [exact (together _ _ _ _ _ Head Later ltac:(lia))|].
    apply (AguaLPendingRuleHistoryTables.prepend (Ready final cut) d n (sub n (W 1)) Pred);
      [|exact Rows].
    exact (retain mid final d (U (add d (W 11))) cut Later ltac:(lia) ltac:(lia) ltac:(lia) Here).
Qed.
Theorem rules fuel src n m vs t :
  PoolSmall m -> Sources m (span m) src n ->
  run P fuel "rules_to_erec" [src;n] m = Ok (vs,t) ->
  exists d, vs = [d;n] /\ Moved m t (span m) /\
    U d + 11 * U n <= span t /\ Each (Ready t (span m)) d n.
Proof.
  intros Small Inputs Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBlockRules.rules_code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & Values & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1478 body] in Body. reduce_body Body.
  destruct (U (W 4294967296) <=? U n) eqn:Guard;reduce_body Body;[discriminate|].
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "erec_alloc" [mul n (W 11)] m) as [[bases reserved]|err] eqn:Alloc;
    reduce_body Body;[|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "rules_to_erec_go" [hd (W 0) bases;src;n] reserved)
    as [[rs final]|err] eqn:Go;reduce_body Body;[|discriminate].
  injection Body as Signal Done. subst sig last vs.
  pose proof (f_equal heap Final) as End. cbn [heap setLoc] in End. subst t.
  destruct (allocation _ _ _ _ _ Small Alloc) as (Before & Lower & High).
  rewrite (proj2 (AguaLPendingBlockRules.allocation_size n Guard)) in High.
  pose proof (limit reserved). pose proof (limit m).
  pose proof (sources _ _ _ _ _ _ Before (Z.le_refl _) ltac:(lia) Inputs) as MovedInputs.
  destruct (walk k (hd (W 0) bases) src n reserved rs final (span m) Lower ltac:(lia)
    MovedInputs Go) as [Writes Rows].
  exists (hd (W 0) bases). split; [reflexivity|].
  split; [exact (together _ _ _ _ _ Before Writes Lower)|].
  split;[pose proof (proj1 Writes);lia|exact Rows].
Qed.

Theorem seed fuel cv a b d n m vs t cut :
  PoolSmall m -> cut <= span m ->
  U d + 11 * U n <= span m -> Each (Ready m cut) d n ->
  run P fuel "rec_info_rec" [cv;a;b;d;n] m = Ok (vs,t) ->
  exists p, vs = [p] /\ Moved m t (span m) /\ U p + 9 <= span t /\
    ld64 t (tier0 136) p = Ok (W 5) /\ AguaLPendingRuleRecursor.Trace input pins t p.
Proof.
  intros Small Prior Size Rows Run.
  destruct (header _ _ _ _ _ _ _ _ _ Small Run)
    as (p & Reply & Keep0 & End & Base & Count & Tag).
  exists p. split; [exact Reply|]. split; [exact Keep0|].
  split; [exact End|]. split; [exact Tag|].
  apply AguaLPendingRuleRecursor.Seed. split; [exact End|]. rewrite Base,Count.
  intro Many. pose proof (proj1 Keep0) as Length. split; [lia|].
  intros j Index Mode Live.
  destruct (retain _ _ _ _ _ Keep0
    (AguaLPendingRuleRecursor.offset_bound m d n Size j Index)
    Prior (proj2 (limit m)) (Rows j Index) Mode Live) as [Fit Origin].
  split;[lia|exact Origin].
Qed.
End Loaded.
End AguaLPendingRuleCopies.
Print Assumptions ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.header_code
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.checked_word
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.allocated_word
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.same
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.together
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.load_earlier
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.row_earlier
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.tag_earlier
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.store
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.allocation
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.body_copy
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.position
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.moved_cell
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.copied
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.copy
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.write_after
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.header
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.compose
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.vector
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.retain
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.sources
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.tail
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.walk
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.rules
  ConLeche.AguaLPendingRuleCopies.AguaLPendingRuleCopies.seed.
