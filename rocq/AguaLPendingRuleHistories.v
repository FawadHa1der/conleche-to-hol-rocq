(** A partial frame on EREC. The excluded interval may be a newly
    reserved rule block. An arbitrary number of appended vectors can
    lie to its right. In particular the first such vector remains usable
    when an older reserved descriptor is initialized underneath it. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLEnvRecReadback AguaLEnvPromoteKeep AguaLErecStoredFields
  AguaLPendingRuleStartHistory AguaLErecAllocMeaning AguaLErecProtection
  AguaLErecProtectionCalls AguaLErecPreserved AguaLArenaPoolReadback
  AguaLFrontIdGet AguaLPendingTempRuleRows AguaLPendingRuleStartFill.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLEnvPromoteKeep AguaLPendingRuleStartHistory
  AguaLErecAllocMeaning AguaLErecProtection AguaLErecProtectionCalls
  AguaLFrontIdGet.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleHistoryWindow.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram W U add set64 exec invoke.
Definition span m := Z.of_nat (List.length (AguaLEnvRecReadback.active m)).
Definition cell m q j := readWord m (tier0 136) (add q (W j)).
Definition Frame m t a b :=
  span m <= span t /\
  forall x, U x < span m -> (U x < a \/ b <= U x) ->
    readWord t (tier0 136) x = readWord m (tier0 136) x.
Lemma limit m : span m <= U (readWord m (tier0 1) (W 129)) /\ span m < wordModulus.
Proof.
  unfold span,AguaLEnvRecReadback.active. rewrite firstn_length.
  pose proof (U_range (readWord m (tier0 1) (W 129))). split;lia.
Qed.
Lemma refl m a b : Frame m m a b.
Proof. split; [lia|intros;reflexivity]. Qed.
Lemma join m t v a b : Frame m t a b -> Frame t v a b -> Frame m v a b.
Proof.
  intros [Len1 P1] [Len2 P2]. split;[lia|].
  intros x Earlier Away. rewrite (P2 x ltac:(lia) Away). exact (P1 _ Earlier Away).
Qed.
Lemma widen m t a b l r : Frame m t a b -> l <= a -> b <= r -> Frame m t l r.
Proof.
  intros [Len Cells] Lo Hi. split;[exact Len|].
  intros x Earlier Away. apply Cells;lia.
Qed.
Lemma kept m t a b : Keep (AguaLEnvRecReadback.active m) t -> Frame m t a b.
Proof.
  intros Keep0. split.
  - unfold span. pose proof (ext_length _ _ (proj2 Keep0)). lia.
  - intros x Earlier _.
    pose proof (AguaLPendingRuleStartFill.prefix m t x (W 1)
      ltac:(rewrite one_unsigned; unfold span in Earlier; lia) Keep0 0
      ltac:(rewrite one_unsigned;lia)) as Read.
    now rewrite add_zero in Read.
Qed.
Lemma stable_call k name args s vs t :
  stable name = true ->
  invoke P (exec P k) name args s = Ok (vs,t) ->
  AguaLErecPreserved.ErecPreserved (heap s) (heap t).
Proof.
  exact (protected_call stable P k name args s vs t (checked_closed _ _ stable_closed)).
Qed.
Lemma stable_frame m t a b :
  AguaLErecPreserved.ErecPreserved m t -> Frame m t a b.
Proof.
  intros [Words Top]. split.
  - unfold span,AguaLEnvRecReadback.active. rewrite Words, Top. lia.
  - intros x Earlier Away. unfold readWord. now rewrite Words.
Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Definition Original m q :=
  cell m q 3 <> W 0 -> cell m q 5 <> W 0 ->
  Produced input pins m (cell m q 4) (cell m q 5).
Definition Carry m cut d n :=
  n <> W 0 -> cut <= U d /\ U d + U n <= span m /\ Produced input pins m d n.
Lemma original_stable m t q :
  AguaLErecPreserved.ErecPreserved m t -> Original m q -> Original t q.
Proof.
  intros [Words _] Prior. unfold Original,cell,readWord. rewrite Words.
  intros Live Many. eapply Reuse; [exact (Prior Live Many)|].
  intros j Index. unfold readWord. now rewrite Words.
Qed.
Lemma carry m t a cut d n :
  Frame m t a cut -> Carry m cut d n -> Carry t cut d n.
Proof.
  intros [Len Cells] Prior Many. destruct (Prior Many) as [Lo [Hi Origin]].
  split; [exact Lo|]. split;[lia|].
  eapply Reuse;[exact Origin|]. intros j Index. apply Cells.
  all: rewrite (AguaLErecStoredFields.address d (U n) j Index)
    by (pose proof (limit m);lia); lia.
Qed.
Theorem histories m :
  (forall q, AguaLPendingTempRuleRows.Rule m q -> Original m q) ->
  Histories input pins m.
Proof.
  intros Rows q d n (mode & Rule & Mode & Live & Base & Count & Many).
  pose proof (Rows q Rule) as Prior. unfold Original,cell in Prior.
  rewrite (front_id_ld64 _ _ _ _ Mode), (front_id_ld64 _ _ _ _ Base),
    (front_id_ld64 _ _ _ _ Count) in Prior. exact (Prior Live Many).
Qed.
End Loaded.
End AguaLPendingRuleHistoryWindow.

(** Recover EREC capacity at any reached call from the checker ABI.
    A successful slice promotion starts no earlier than the former
    active prefix and terminates at the new end of that prefix. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLEnvRecReadback AguaLEnvPromoteKeep AguaLErecStoredFields
  AguaLPendingRuleStartHistory
  AguaLErecAllocMeaning AguaLErecInitializedPool AguaLEnvPromoteSlice
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaCheckerTable AguaCheckerAbi.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLEnvPromoteKeep AguaLPendingRuleStartHistory
  AguaLPendingRuleHistoryWindow AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleHistoryAllocation.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram checkerTable W U abiFuelM exec invoke.
Lemma normal k c s t :
  step P (exec P k) c s = Ok (Normal,t) -> PoolSmall (heap s) -> PoolSmall (heap t).
Proof.
  intros Run Good.
  pose proof (proj2 (post_sizes (@fsound_stepExec P k c s AguaLBce.empty Normal t
    Run (holds_empty s)))) as Sizes.
  unfold PoolSmall. rewrite Sizes. exact Good.
Qed.
Lemma reached input pins owner k c s :
  site abiFuelM (loaded input pins) owner k c s -> PoolSmall (heap s).
Proof.
  intro Path. unfold site in Path.
  induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Cond|owner k test a s Path IH Cond
    |owner k test a s mid Path IH Cond Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - exact (initial_pool checkerTable input pins checker_abi_table_valid).
  - exact IH.
  - exact (normal _ _ _ _ Prefix IH).
  - exact IH.
  - exact IH.
  - exact (normal _ _ _ _ Body IH).
  - exact IH.
Qed.
Lemma fresh k tag depth src n s vs t :
  PoolSmall (heap s) ->
  invoke P (exec P k) "promote_slice" [tag;depth;src;n] s = Ok (vs,t) ->
  exists d, vs = [d] /\ span (heap s) <= U d /\ span (heap t) = U d + U n.
Proof.
  intros Small Call.
  destruct (AguaLEnvPromoteSlice.invocation _ _ _ _ _ _ _ _ Small Call)
    as [_ (fuel & d & mid & ws & _ & Reply & Alloc & Walk & _ & Top & _)].
  destruct Alloc as (Base & _ & Room & _ & Pool & _).
  destruct (AguaLEnvPromoteSlice.footprint _ _ _ _ _ _ _ _ _ Walk)
    as [_ [_ Area]].
  exists d. split;[exact Reply|]. split.
  - rewrite Base. exact (proj1 (limit _)).
  - unfold span,AguaLEnvRecReadback.active. rewrite firstn_length,Top,Area,
      AguaLEnvPromoteSlice.write_size,Pool.
    pose proof (U_range d). pose proof (U_range n). lia.
Qed.
Lemma appended k tag depth src n s vs t a b :
  PoolSmall (heap s) ->
  invoke P (exec P k) "promote_slice" [tag;depth;src;n] s = Ok (vs,t) ->
  Frame (heap s) (heap t) a b.
Proof.
  intros Small Call. apply kept. eapply grow;[|exact Call|].
  - split;[exact Small|intros i v Present; exact Present].
  - exact (proj1 (AguaLEnvPromoteSlice.invocation _ _ _ _ _ _ _ _ Small Call)).
Qed.
End AguaLPendingRuleHistoryAllocation.

(** These stores do not append. They update an earlier reservation.
    Track both the frame around the reserved slot and the actual new
    descriptor values. The second fact will link a reached promote_fire
    result to the row observed by a worker. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLEnvRecReadback AguaLEnvPromoteKeep AguaLErecStoredFields
  AguaLPendingRuleStartHistory
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLArenaPromotionList
  AguaLEnvPromoteCv AguaLEnvPromoteStores AguaLEnvPromoteRules
  AguaCheckerSourcePart015 AguaCheckerSourcePart046.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLEnvPromoteKeep AguaLPendingRuleStartHistory
  AguaLPendingRuleHistoryWindow
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLArenaPromotionList
  AguaLEnvPromoteCv.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleHistoryWriters.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb ld64 bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Lemma one m d v l r :
  l <= U d < r -> Frame m (set64 m (tier0 136) d v) l r.
Proof.
  intro Inside. split.
  - unfold span,AguaLEnvRecReadback.active. rewrite !firstn_length,
      read_word_set64_other by discriminate. rewrite size_set64. lia.
  - intros x Earlier Away. apply read_word_set64_index. intro E. subst x. lia.
Qed.

Local Ltac stores fuel t code Run :=
  let sig := fresh "sig" in let last := fresh "last" in
  let Body := fresh "Body" in let Final := fresh "Final" in
  destruct (@invoke_body _ _ _ _ _ _ _ _ code Run)
    as (sig & last & Body & _ & Final);
  subst t; cbn [heap];
  destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate|];
  rewrite exec_unroll in Body;
  cbn [AguaCheckerSourceFn0484 AguaCheckerSourceFn0486 body step evalArgs
    evalE evalBin bind locals localsInit nth heap] in Body;
  repeat match type of Body with
  | context [if bound ?address ?array then _ else _] =>
      let Slot := fresh "Slot" in
      destruct (bound address array) eqn:Slot; reduce_body Body; [|discriminate]
  end;
  injection Body as Signal StateEq; subst sig last; cbn [heap setHeap].

Local Ltac frame_stores :=
  repeat match goal with
  | |- Frame ?m (set64 ?prev _ ?addr ?v) ?l ?r =>
      refine (join m prev _ l r _ (one prev addr v l r ltac:(lia)))
  end; apply AguaLPendingRuleHistoryWindow.refl.

Lemma triple fuel d a b c s vs t l r :
  l <= U d -> U d + 3 <= r -> r < wordModulus ->
  invoke P (exec P fuel) "erec_wr3" [d;a;b;c] s = Ok (vs,t) ->
  Frame (heap s) (heap t) l r.
Proof.
  intros Lo Hi Short Run.
  assert (A1 : U (add d (W 1)) = U d + 1)
    by (apply (AguaLErecStoredFields.address _ 3); lia).
  assert (A2 : U (add d (W 2)) = U d + 2)
    by (apply (AguaLErecStoredFields.address _ 3); lia).
  stores fuel t AguaLEnvPromoteStores.wr3_code Run. frame_stores.
Qed.

Lemma five fuel q tag d n ptr len s vs t :
  U q + 11 < wordModulus ->
  invoke P (exec P fuel) "erec_wr5" [add q (W 3);tag;d;n;ptr;len] s = Ok (vs,t) ->
  Frame (heap s) (heap t) (U q) (U q + 11) /\
  cell (heap t) q 3 = tag /\ cell (heap t) q 4 = d /\ cell (heap t) q 5 = n.
Proof.
  intros Short Run.
  pose proof (AguaLErecStoredFields.address q 11 3 ltac:(lia) Short) as A0.
  assert (Offset : forall i, 0 <= i < 5 ->
    U (add (add q (W 3)) (W i)) = U q + 3 + i).
  { intros i Range. rewrite (AguaLErecStoredFields.address _ 5 i Range) by lia. lia. }
  pose proof (Offset 1 ltac:(lia)) as A1. pose proof (Offset 2 ltac:(lia)) as A2.
  pose proof (Offset 3 ltac:(lia)) as A3. pose proof (Offset 4 ltac:(lia)) as A4.
  stores fuel t AguaLEnvPromoteStores.wr5_code Run.
  split; [frame_stores|].
  assert (Third : add q (W 4) = add (add q (W 3)) (W 1))
    by (rewrite add_assoc,add_word_constants;reflexivity).
  assert (Fourth : add q (W 5) = add (add q (W 3)) (W 2))
    by (rewrite add_assoc,add_word_constants;reflexivity).
  unfold cell. rewrite Third,Fourth.
  split; [|split]; repeat rewrite read_word_set64_index by
    (intro Same; apply (f_equal U) in Same; lia);
    apply read_word_here; assumption.
Qed.

Lemma outer fuel d src a b s values t :
  U d + 11 < wordModulus ->
  invoke P (exec P fuel) "rule_wr" [d;src;a;b] s = Ok (values,t) ->
  Frame (heap s) (heap t) (U d) (U d + 11).
Proof.
  intros Short Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLEnvPromoteRules.write_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1476 body step evalArgs evalE evalBin bind locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_rd2" [add src (W 1)] (heap s))
    as [[xs m1]|err] eqn:Read1; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_rd2" [add src (W 9)] m1)
    as [[ys m2]|err] eqn:Read2; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_wr3"
    [d;a;hd (W 0) xs;hd (W 0) (tl xs)] m2)
    as [[ws m3]|err] eqn:Write1; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_wr3"
    [add d (W 8);b;hd (W 0) ys;hd (W 0) (tl ys)] m3)
    as [[writes final]|err] eqn:Write2; reduce_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig u t values.
  pose proof (stable_call k "erec_rd2" _ (State (heap s) (localsInit [])) _ _
    eq_refl (from_run _ _ _ _ _ _ Read1)) as K1.
  pose proof (stable_call k "erec_rd2" _ (State m1 (localsInit [])) _ _
    eq_refl (from_run _ _ _ _ _ _ Read2)) as K2.
  pose proof (AguaLErecStoredFields.address d 11 8 ltac:(lia) Short) as A8.
  refine (join _ m1 _ _ _ (stable_frame _ _ _ _ K1) _).
  refine (join _ m2 _ _ _ (stable_frame _ _ _ _ K2) _).
  refine (join _ m3 _ _ _ _ _).
  - exact (triple k d _ _ _ (State m2 (localsInit [])) _ _ (U d) (U d + 11)
      ltac:(lia) ltac:(lia) Short (from_run _ _ _ _ _ _ Write1)).
  - exact (triple k (add d (W 8)) _ _ _ (State m3 (localsInit [])) _ _ (U d) (U d + 11)
      ltac:(lia) ltac:(lia) Short (from_run _ _ _ _ _ _ Write2)).
Qed.
End AguaLPendingRuleHistoryWriters.

(** Follow both branches of promote_fire and both allocations on its
    level-bearing branch. The expression call extends the active prefix,
    preserving the reached level result through the intervening writes. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLEnvRecReadback AguaLEnvPromoteKeep AguaLErecStoredFields
  AguaLPendingRuleStartHistory
  AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLArenaPromotionList AguaLEnvPromoteCv
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLArenaPoolReadback AguaLFrontIdGet AguaLEnvPromoteFlow
  AguaCheckerSourcePart015 AguaCheckerSourcePart041.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLEnvPromoteKeep AguaLPendingRuleStartHistory
  AguaLPendingRuleHistoryWindow AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLArenaPromotionList AguaLEnvPromoteCv
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLArenaPoolReadback AguaLFrontIdGet.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleHistoryFire.
Local Notation P := AguaCheckerSourceProgram.

Lemma read_code : lookup P "erec_rd5" = Some AguaCheckerSourceFn0480.
Proof. reflexivity. Qed.
Lemma code : lookup P "promote_fire" = Some AguaCheckerSourceFn1342.
Proof. reflexivity. Qed.
Lemma tag : W 1 <> W 0.
Proof. intro E. apply (f_equal U) in E. rewrite one_unsigned,zero_unsigned in E. discriminate. Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U add sub X64Words.eqb ld64 bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).

Definition Started k depth src m :=
  At "promote_fire" k (body AguaCheckerSourceFn1342)
    (State m (localsInit [depth;src])).

Lemma read fuel src m vs t :
  run P fuel "erec_rd5" [add src (W 3)] m = Ok (vs,t) ->
  exists mode p n e len, vs = [mode;p;n;e;len] /\ t = m /\
    cell m src 3 = mode /\ cell m src 4 = p /\ cell m src 5 = n.
Proof.
  intro Run. pose proof (from_run _ _ _ _ _ _ Run) as Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ read_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0480 body] in Body.
  reduce_body Body.
  destruct (ld64 m (tier0 136) (add src (W 3))) as [mode|err] eqn:A;
    reduce_body Body;[|discriminate].
  destruct (ld64 m (tier0 136) (add (add src (W 3)) (W 1))) as [p|err] eqn:B;
    reduce_body Body;[|discriminate].
  destruct (ld64 m (tier0 136) (add (add src (W 3)) (W 2))) as [n|err] eqn:C;
    reduce_body Body;[|discriminate].
  destruct (ld64 m (tier0 136) (add (add src (W 3)) (W 3))) as [e|err];
    reduce_body Body;[|discriminate].
  destruct (ld64 m (tier0 136) (add (add src (W 3)) (W 4))) as [len|err];
    reduce_body Body;[|discriminate].
  injection Body as Signal Done. subst sig u vs.
  rewrite add_assoc,add_word_constants in B,C.
  exists mode,p,n,e,len. split;[reflexivity|]. split;[exact (f_equal heap Last)|].
  exact (conj (front_id_ld64 _ _ _ _ A) (conj (front_id_ld64 _ _ _ _ B)
    (front_id_ld64 _ _ _ _ C))).
Qed.
Definition ready m depth src p n e len :=
  setLocs (State m (localsInit [depth;src]))
    [2%nat;3%nat;4%nat;5%nat;6%nat] [W 1;p;n;e;len].
Definition actual := [Const (W 1);Var 0;Var 3;Var 4].
Lemma levels k depth src m p n e len :
  Started (Datatypes.S k) depth src m ->
  run P k "erec_rd5" [add src (W 3)] m = Ok ([W 1;p;n;e;len],m) ->
  At "promote_fire" (Datatypes.S k) (Call [7%nat] "promote_slice" actual)
    (ready m depth src p n e len).
Proof.
  intros Path Load. unfold Started in Path. cbn [body AguaCheckerSourceFn1342] in Path.
  assert (Read : step P (exec P k) (Call [2%nat;3%nat;4%nat;5%nat;6%nat]
    "erec_rd5" [Binary BAdd (Var 1) (Const (W 3))])
    (State m (localsInit [depth;src])) = Ok (Normal,ready m depth src p n e len)).
  { cbn [step evalArgs evalE evalBin bind locals localsInit nth].
    rewrite invoke_from_run. cbn [heap]. rewrite Load. reflexivity. }
  pose proof (@Second _ _ _ _ _ _ _ _ _ _ Path Read) as Guard.
  assert (Forward : step P (exec P k) (Ite (Compare AguaL.Ne (Var 2) (Const (W 1)))
    (Return [Var 2;Const (W 0);Const (W 0);Const (W 0);Const (W 0)]) Skip)
    (ready m depth src p n e len) = Ok (Normal,ready m depth src p n e len)).
  { cbn [step evalC evalCmp evalE bind ready locals setLocs setLoc hd tl Nat.eqb].
    rewrite X64Words.eqb_refl. reflexivity. }
  exact (@First _ _ _ _ _ _ _ _ _ (@Second _ _ _ _ _ _ _ _ _ _ Guard Forward)).
Qed.

Lemma result k depth src m p n e len vs mid ex t cut :
  Started (Datatypes.S k) depth src m ->
  run P k "erec_rd5" [add src (W 3)] m = Ok ([W 1;p;n;e;len],m) ->
  run P k "promote_slice" [W 1;depth;p;n] m = Ok (vs,mid) ->
  run P k "promote_slice" [W 2;depth;e;len] mid = Ok (ex,t) ->
  (n <> W 0 -> Produced input pins m p n) -> cut <= span m ->
  Carry input pins t cut (hd (W 0) vs) n.
Proof.
  intros Path Read Level Expr Prior Lower.
  pose proof (levels _ _ _ _ _ _ _ _ Path Read) as Site.
  assert (Small : PoolSmall m)
    by exact (AguaLPendingRuleHistoryAllocation.reached input pins _ _ _ _ Site).
  pose proof (from_run _ _ _ _ _ _ Level) as FirstRun.
  destruct (AguaLPendingRuleHistoryAllocation.fresh k _ _ _ _ (State m (localsInit []))
    _ _ Small FirstRun) as (d & Values & Lo & Hi).
  subst vs. cbn [heap] in Lo,Hi. cbn [hd].
  pose proof (call_pool _ _ _ _ _ _ _ FirstRun Small) as Small2.
  refine (carry input pins mid t cut cut d n _ _).
  - exact (AguaLPendingRuleHistoryAllocation.appended k _ _ _ _ (State mid (localsInit []))
      _ _ cut cut Small2 (from_run _ _ _ _ _ _ Expr)).
  - intro Many. split; [lia|]. split; [lia|].
    refine (Promote input pins k actual (ready m depth src p n e len) depth p n d
      (State mid (locals (ready m depth src p n e len))) Site eq_refl _ (Prior Many)).
    rewrite invoke_from_run.
    change (match run P k "promote_slice" [W 1;depth;p;n] m with
      | Ok (xs,z) => Ok (xs,State z (locals (ready m depth src p n e len)))
      | Error err => Error err end =
      Ok ([d],State mid (locals (ready m depth src p n e len)))).
    now rewrite Level.
Qed.
Definition Reply m cut vs := exists mode d n e len, vs = [mode;d;n;e;len] /\
  Carry input pins m cut d n.

Theorem fire fuel depth src m vs t cut :
  Started fuel depth src m ->
  run P fuel "promote_fire" [depth;src] m = Ok (vs,t) ->
  Original input pins m src -> cut <= span m ->
  Reply t cut vs.
Proof.
  intros Path Run Prior Lower. pose proof (from_run _ _ _ _ _ _ Run) as Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code Call) as (sig & u & Body & Values & Last).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1342 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "erec_rd5" [add src (W 3)] m) as [[row a]|err] eqn:Load;
    [|reduce_body Body;discriminate].
  destruct (read _ _ _ _ _ Load) as (mode & p & n & e & len & Row & Same & A & B & C).
  subst row a. reduce_body Body.
  destruct (X64Words.eqb mode (W 1)) eqn:Test;cbn [negb] in Body;reduce_body Body.
  - apply X64Words.eqb_spec in Test. rewrite Test in Load,A.
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "promote_slice" [W 1;depth;p;n] m)
      as [[ds mid]|err] eqn:Level; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "promote_slice" [W 2;depth;e;len] mid)
      as [[xs last]|err] eqn:Expr; reduce_body Body; [|discriminate].
    injection Body as Signal Done. subst sig u vs.
    pose proof (f_equal heap Last) as End. cbn [heap setLoc] in End. subst t.
    unfold Original in Prior. rewrite A,B,C in Prior.
    exists (W 1),(hd (W 0) ds),n,(hd (W 0) xs),len. split; [reflexivity|].
    exact (result _ _ _ _ _ _ _ _ _ _ _ _ _ Path Load Level Expr (Prior tag) Lower).
  - injection Body as Signal Done. subst sig u vs.
    exists mode,(W 0),(W 0),(W 0),(W 0). split; [reflexivity|].
    intro Many. exfalso. exact (Many eq_refl).
Qed.
End Loaded.
End AguaLPendingRuleHistoryFire.

(** Install one promoted rule in its reserved eleven-word slot.
    A later batch may place further descriptors between this slot and
    cut. The new nonempty level slice lies entirely above cut. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLEnvRecReadback AguaLEnvPromoteKeep AguaLErecStoredFields
  AguaLPendingRuleStartHistory
  AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLArenaPromotionList AguaLEnvPromoteCv
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLEnvPromoteFlow AguaLEnvPromoteRules AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLEnvPromoteKeep AguaLPendingRuleStartHistory
  AguaLPendingRuleHistoryWindow AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLArenaPromotionList AguaLEnvPromoteCv
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleHistorySingle.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram abiFuelM W U add sub X64Words.eqb ld64 bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).

Definition Started k depth src q m :=
  At "promote_rule" k (body AguaCheckerSourceFn1354)
    (State m (localsInit [depth;src;q])).
Definition Installed m cut q :=
  Carry input pins m cut (cell m q 4) (cell m q 5).
Lemma original m cut q : Installed m cut q -> Original input pins m q.
Proof.
  intros Fresh _ Many. exact (proj2 (proj2 (Fresh Many))).
Qed.
Lemma path k depth src q m names a :
  Started (Datatypes.S k) depth src q m ->
  run P k "pn_at" [depth;src] m = Ok (names,a) ->
  AguaLPendingRuleHistoryFire.Started input pins k depth src a.
Proof.
  intros Path Read. unfold Started in Path. cbn [body AguaCheckerSourceFn1354] in Path.
  assert (FirstCall : step P (exec P k) (Call [3%nat] "pn_at" [Var 0;Var 1])
    (State m (localsInit [depth;src;q])) =
    Ok (Normal,setLocs (State a (localsInit [depth;src;q])) [3%nat] names)).
  { cbn [step evalArgs evalE bind locals localsInit nth]. rewrite invoke_from_run.
    cbn [heap]. rewrite Read. reflexivity. }
  pose proof (@Second _ _ _ _ _ _ _ _ _ _ Path FirstCall) as Next.
  exact (@Descend _ _ _ _ _ _ _ _ _ _ [depth;src] _
    (@First _ _ _ _ _ _ _ _ _ Next) eq_refl AguaLPendingRuleHistoryFire.code).
Qed.
Lemma fire_frame k depth src m values t l r :
  AguaLPendingRuleHistoryFire.Started input pins k depth src m ->
  run P k "promote_fire" [depth;src] m = Ok (values,t) ->
  Frame m t l r.
Proof.
  intros Path Run. apply kept.
  apply (AguaLEnvPromoteFlow.fire (AguaLEnvRecReadback.active m) k depth src
    (State m (localsInit [])) values (State t (localsInit []))).
  - split; [|intros i v At0; exact At0].
    exact (AguaLPendingRuleHistoryAllocation.reached input pins _ _ _ _ Path).
  - exact (from_run _ _ _ _ _ _ Run).
Qed.
Theorem single fuel f src q m values t cut :
  Started fuel f src q m ->
  run P fuel "promote_rule" [f;src;q] m = Ok (values,t) ->
  Original input pins m src -> U q + 11 <= cut -> cut <= span m ->
  Frame m t (U q) (U q + 11) /\ Installed t cut q.
Proof.
  intros Path Run Prior Lo Hi. pose proof (from_run _ _ _ _ _ _ Run) as Call.
  assert (Short : U q + 11 < wordModulus) by (pose proof (limit m);lia).
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLEnvPromoteRules.rule_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1354 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "pn_at" [f;src] m)
    as [[n m1]|err] eqn:Pn; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "promote_fire" [f;src] m1)
    as [[xs m2]|err] eqn:Fire; reduce_body Body; [|discriminate].
  pose proof (path _ _ _ _ _ _ _ Path Pn) as Called.
  pose proof (stable_call k "pn_at" _ (State m (localsInit [])) _ _
    eq_refl (from_run _ _ _ _ _ _ Pn)) as St1.
  pose proof (stable_frame _ _ (U q) (U q + 11) St1) as K1. cbn [heap] in K1.
  pose proof (fire_frame _ _ _ _ _ _ (U q) (U q + 11) Called Fire) as K2.
  destruct (AguaLPendingRuleHistoryFire.fire input pins _ _ _ _ _ _ cut Called Fire
    (original_stable input pins m m1 src St1 Prior) ltac:(pose proof (proj1 K1);lia))
    as (mode & d & count & ptr & len & Reply & Vector).
  subst xs. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "pe_at" [f;add src (W 8)] m2)
    as [[e m3]|err] eqn:Pe; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "rule_wr" [q;src;hd (W 0) n;hd (W 0) e] m3)
    as [[ws m4]|err] eqn:Write; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "erec_wr5" [add q (W 3);mode;d;count;ptr;len] m4)
    as [[writes final]|err] eqn:Fill; reduce_body Body; [|discriminate].
  injection Body as Signal Done. subst sig u.
  pose proof (f_equal heap Last) as End. cbn [heap setLoc] in End. subst t.
  pose proof (stable_call k "pe_at" _ (State m2 (localsInit [])) _ _
    eq_refl (from_run _ _ _ _ _ _ Pe)) as St3.
  pose proof (stable_frame _ _ (U q) (U q + 11) St3) as K3. cbn [heap] in K3.
  pose proof (AguaLPendingRuleHistoryWriters.outer k q src _ _
    (State m3 (localsInit [])) _ _ Short (from_run _ _ _ _ _ _ Write)) as K4.
  destruct (AguaLPendingRuleHistoryWriters.five k q mode d count ptr len
    (State m4 (localsInit [])) _ _ Short (from_run _ _ _ _ _ _ Fill))
    as (K5 & Mode & Base & Count).
  cbn [heap] in K4,K5,Base,Count.
  pose proof (join _ _ _ _ _ K3 (join _ _ _ _ _ K4 K5)) as Stores.
  split.
  - exact (join _ _ _ _ _ K1 (join _ _ _ _ _ K2 Stores)).
  - unfold Installed. rewrite Base,Count.
    exact (carry input pins m2 final (U q) cut d count
      (widen _ _ _ _ _ _ Stores (Z.le_refl _) Lo) Vector).
Qed.
End Loaded.
End AguaLPendingRuleHistorySingle.

(** Address arithmetic and frame obligations for a batch of rules.
    Source vectors end within the committed region. Fresh level vectors
    begin beyond the entire reserved output block. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLEnvRecReadback AguaLEnvPromoteKeep AguaLErecStoredFields
  AguaLPendingRuleStartHistory
  AguaLPendingTempRuleLookup AguaLArenaPoolReadback.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLEnvPromoteKeep AguaLPendingRuleStartHistory
  AguaLPendingRuleHistoryWindow AguaLArenaPoolReadback.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleHistoryTables.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque W U add sub.
Definition entry base j := add base (W (11*j)).
Definition Each (R : word -> Prop) base n :=
  forall j, 0 <= j < U n -> R (entry base j).
Lemma head (R : word -> Prop) base n : Each R base n -> 0 < U n -> R base.
Proof.
  intros Rows Many. pose proof (Rows 0 ltac:(lia)) as Zero.
  unfold entry in Zero. replace (11 * 0) with 0 in Zero by lia. now rewrite add_zero in Zero.
Qed.
Lemma next base j : entry (add base (W 11)) j = entry base (1+j).
Proof.
  unfold entry. rewrite add_assoc,add_word_constants.
  replace (11 + 11 * j) with (11 * (1 + j)) by lia. reflexivity.
Qed.
Lemma prepend (R : word -> Prop) base n rest :
  U rest = U n - 1 ->
  R base -> Each R (add base (W 11)) rest -> Each R base n.
Proof.
  intros Pred First Later j Range. destruct (Z.eq_dec j 0) as [->|More].
  - unfold entry. replace (11 * 0) with 0 by lia. now rewrite add_zero.
  - pose proof (Later (j-1) ltac:(lia)) as Pick. rewrite next in Pick.
    replace (1+(j-1)) with j in Pick by lia. exact Pick.
Qed.
Lemma selected (R : word -> Prop) base n j :
  Each R base n -> U j < U n -> R (AguaLPendingTempRuleLookup.addr base j).
Proof.
  intros Rows Live. pose proof (Rows (U j) (conj (proj1 (U_range j)) Live)) as Pick.
  unfold AguaLPendingTempRuleLookup.addr,mul. rewrite U_W.
  change (R (add base (W (11 * U j)))). exact Pick.
Qed.
Lemma fields m t q l r :
  Frame m t l r -> U q + 11 <= l -> U q + 11 <= span m ->
  forall j, 0 <= j < 11 -> cell t q j = cell m q j.
Proof.
  intros [_ Read] Earlier Allocated j Range. unfold cell. apply Read.
  all: rewrite (AguaLErecStoredFields.address q 11 j Range) by
    (pose proof (limit m);lia);lia.
Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation Done := (AguaLPendingRuleHistorySingle.Installed input pins).
Definition Source m bound0 q :=
  cell m q 3 <> W 0 -> cell m q 5 <> W 0 ->
  U (cell m q 4) + U (cell m q 5) <= bound0 /\
  Produced input pins m (cell m q 4) (cell m q 5).
Lemma original m b q : Source m b q -> Original input pins m q.
Proof. intros Src Mode Many. exact (proj2 (Src Mode Many)). Qed.
Lemma earlier m t l r b q :
  Frame m t l r -> U q + 11 <= b -> b <= l -> b <= span m ->
  Source m b q -> Source t b q.
Proof.
  intros Writes Inside Earlier Allocated Src.
  pose proof (fields m t q l r Writes ltac:(lia) ltac:(lia)) as Eq.
  unfold Source. rewrite (Eq 3 ltac:(lia)),(Eq 4 ltac:(lia)),(Eq 5 ltac:(lia)).
  intros Mode Many. destruct (Src Mode Many) as [End Prior].
  split;[exact End|]. eapply Reuse;[exact Prior|]. intros j Range. apply (proj2 Writes).
  all: rewrite (AguaLErecStoredFields.address (cell m q 4) (U (cell m q 5)) j Range) by
    (pose proof (limit m);lia);lia.
Qed.
Lemma tail m t src n rest b q :
  Frame m t (U q) (U q + 11) ->
  U src + 11 * U n <= b -> b <= U q -> b <= span m ->
  U rest = U n - 1 -> Each (Source m b) src n ->
  Each (Source t b) (add src (W 11)) rest.
Proof.
  intros Writes Size Before Allocated Pred All j Range. rewrite next.
  apply (earlier _ _ _ _ b _ Writes);[|exact Before|exact Allocated|apply All;lia].
  unfold entry. rewrite (AguaLErecStoredFields.address src (11 * U n) (11 * (1+j)))
    by (pose proof (limit m);lia). lia.
Qed.
Lemma finished m t q l r cut :
  Frame m t l r -> U q + 11 <= l -> r <= cut -> cut <= span m ->
  U q + 11 <= cut -> Done m cut q -> Done t cut q.
Proof.
  intros Writes Before Upper Allocated Room Prior.
  pose proof (fields m t q l r Writes Before ltac:(lia)) as Eq.
  unfold AguaLPendingRuleHistorySingle.Installed.
  rewrite (Eq 4 ltac:(lia)),(Eq 5 ltac:(lia)).
  exact (carry input pins m t l cut _ _ (widen _ _ _ _ _ _ Writes (Z.le_refl _) Upper) Prior).
Qed.
Lemma reusable m b q cut :
  span m <= b -> Done m cut q -> Source m b q.
Proof.
  intros Bound Fresh _ Many. destruct (Fresh Many) as [_ [Upper Origin]].
  split; [lia|exact Origin].
Qed.
End Loaded.
End AguaLPendingRuleHistoryTables.

(** Induct over the actual recursive promotion of an entire rule
    array. The enclosing allocation supplies room for the descriptors.
    Source descriptors and their level cells lie below that reservation.
    No width premise or post-call row validity is assumed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLEnvRecReadback AguaLEnvPromoteKeep AguaLErecStoredFields
  AguaLPendingRuleStartHistory
  AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLArenaPromotionList AguaLEnvPromoteCv
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingBasisWidth AguaLPendingTempRuleLookup
  AguaLEnvPromoteRules AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLEnvPromoteKeep AguaLPendingRuleStartHistory
  AguaLPendingRuleHistoryWindow AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLArenaPromotionList AguaLEnvPromoteCv
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingRuleHistoryTables.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleHistoryBatch.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram abiFuelM W U add sub X64Words.eqb ld64 bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).

Local Notation Done := (AguaLPendingRuleHistorySingle.Installed input pins).
Local Notation Before := (AguaLPendingRuleHistoryTables.Source input pins).
Definition Started k f src n q m :=
  At "promote_rules" k (body AguaCheckerSourceFn1355)
    (State m (localsInit [f;src;n;q])).
Definition following := Seq
  (Call [4%nat] "promote_rule" [Var 0;Var 1;Var 3])
  (Seq (Call [4%nat] "promote_rules"
    [Var 0;Binary BAdd (Var 1) (Const (W 11));Binary BSub (Var 2) (Const (W 1));
      Binary BAdd (Var 3) (Const (W 11))]) (Return [Const (W 0)])).
Lemma skip k f src n q m :
  Started (Datatypes.S k) f src n q m -> X64Words.eqb n (W 0) = false ->
  At "promote_rules" (Datatypes.S k) following (State m (localsInit [f;src;n;q])).
Proof.
  intros Path More. unfold Started in Path. cbn [body AguaCheckerSourceFn1355] in Path.
  assert (Guard : step P (exec P k)
    (Ite (Compare AguaL.Eq (Var 2) (Const (W 0))) (Return [Const (W 0)]) Skip)
    (State m (localsInit [f;src;n;q])) = Ok (Normal,State m (localsInit [f;src;n;q]))).
  { cbn [step evalC evalCmp evalE bind locals localsInit nth].
    rewrite More. reflexivity. }
  exact (@Second _ _ _ _ _ _ _ _ _ _ Path Guard).
Qed.
Lemma paths k f src n q m xs mid :
  Started (Datatypes.S k) f src n q m -> X64Words.eqb n (W 0) = false ->
  run P k "promote_rule" [f;src;q] m = Ok (xs,mid) ->
  AguaLPendingRuleHistorySingle.Started input pins k f src q m /\
  Started k f (add src (W 11)) (sub n (W 1)) (add q (W 11)) mid.
Proof.
  intros Path More Head.
  pose proof (skip _ _ _ _ _ _ Path More) as Calls. unfold following in Calls.
  split.
  - exact (@Descend _ _ _ _ _ _ _ _ _ _ [f;src;q] _
      (@First _ _ _ _ _ _ _ _ _ Calls) eq_refl AguaLEnvPromoteRules.rule_code).
  - assert (One : step P (exec P k) (Call [4%nat] "promote_rule" [Var 0;Var 1;Var 3])
      (State m (localsInit [f;src;n;q])) =
      Ok (Normal,setLocs (State mid (localsInit [f;src;n;q])) [4%nat] xs)).
    { cbn [step evalArgs evalE bind locals localsInit nth]. rewrite invoke_from_run.
      cbn [heap]. rewrite Head. reflexivity. }
    pose proof (@Second _ _ _ _ _ _ _ _ _ _ Calls One) as Remaining.
    exact (@Descend _ _ _ _ _ _ _ _ _ _
      [f;add src (W 11);sub n (W 1);add q (W 11)] _
      (@First _ _ _ _ _ _ _ _ _ Remaining) eq_refl AguaLEnvPromoteRules.rules_code).
Qed.
Lemma advance x n : 0 < U n -> U x + 11 * U n < wordModulus ->
  U (add x (W 11)) = U x + 11.
Proof.
  intros Many End. rewrite add_unsigned,U_W.
  change ((U x + 11) mod wordModulus = U x + 11).
  apply Z.mod_small. pose proof (U_range x). lia.
Qed.

Theorem batch fuel f src n q m vs t b cut :
  Started fuel f src n q m ->
  run P fuel "promote_rules" [f;src;n;q] m = Ok (vs,t) ->
  U src + 11 * U n <= b -> b <= U q ->
  U q + 11 * U n <= cut -> cut <= span m ->
  Each (Before m b) src n ->
  Frame m t (U q) (U q + 11 * U n) /\ Each (Done t cut) q n.
Proof.
  revert f src n q m vs t b cut. induction fuel as [|k IH];
    intros f src n q m vs t b cut Path Run Size Lower Room Upper Prior;
    pose proof (from_run _ _ _ _ _ _ Run) as Call;
    destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLEnvPromoteRules.rules_code Call)
      as (sig & u & Body & Values & Last); [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1355 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  - injection Body as Signal Done0. subst sig u.
    pose proof (f_equal heap Last) as End. cbn [heap] in End. subst t.
    split; [apply AguaLPendingRuleHistoryWindow.refl|].
    apply X64Words.eqb_spec in Empty. subst n. intros j Range. rewrite zero_unsigned in Range. lia.
  - rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run P k "promote_rule" [f;src;q] m)
      as [[xs mid]|err] eqn:One; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P k "promote_rules" [f;add src (W 11);sub n (W 1);add q (W 11)] mid)
      as [[ys final]|err] eqn:More; reduce_body Body; [|discriminate].
    injection Body as Signal Done0. subst sig u.
    pose proof (f_equal heap Last) as End. cbn [heap setLoc] in End. subst t.
    pose proof (AguaLPendingBasisWidth.pred n Empty) as Pred.
    pose proof (U_range (sub n (W 1))) as Range. pose proof (limit m) as Max.
    assert (Many : 0 < U n) by lia.
    pose proof (advance src n Many ltac:(lia)) as Src.
    pose proof (advance q n Many ltac:(lia)) as Dst.
    destruct (paths _ _ _ _ _ _ _ _ Path Empty One) as [CallOne CallMore].
    pose proof (AguaLPendingRuleHistoryTables.head _ _ _ Prior Many) as First.
    destruct (AguaLPendingRuleHistorySingle.single input pins _ _ _ _ _ _ _ cut
      CallOne One (AguaLPendingRuleHistoryTables.original input pins m b src First) ltac:(lia) Upper) as [Frame1 Row].
    pose proof (proj1 Frame1) as Growth.
    pose proof (AguaLPendingRuleHistoryTables.tail input pins m mid src n
      (sub n (W 1)) b q Frame1 Size Lower ltac:(lia) Pred Prior) as Rest.
    destruct (IH _ _ _ _ _ _ _ b cut CallMore More
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Rest) as [Frame2 Rows].
    split.
    + refine (join m mid final _ _ _ _).
      * exact (widen _ _ _ _ (U q) (U q + 11 * U n) Frame1 ltac:(lia) ltac:(lia)).
      * exact (widen _ _ _ _ (U q) (U q + 11 * U n) Frame2 ltac:(lia) ltac:(lia)).
    + apply (prepend (Done final cut) q n (sub n (W 1)) Pred); [|exact Rows].
      exact (finished input pins mid final q _ _ cut Frame2 ltac:(lia)
        ltac:(lia) ltac:(lia) ltac:(lia) Row).
Qed.

Theorem selected fuel f src n q m vs t j :
  Started fuel f src n q m ->
  run P fuel "promote_rules" [f;src;n;q] m = Ok (vs,t) ->
  U src + 11 * U n <= U q -> U q + 11 * U n <= span m ->
  Each (Before m (U q)) src n -> U j < U n ->
  Original input pins t (AguaLPendingTempRuleLookup.addr q j).
Proof.
  intros Path Run SourceRoom Space Prior InRange.
  destruct (batch _ _ _ _ _ _ _ _ (U q) (U q + 11 * U n)
    Path Run SourceRoom (Z.le_refl _) (Z.le_refl _) Space Prior) as [_ Rows].
  exact (AguaLPendingRuleHistorySingle.original input pins t _ _
    (AguaLPendingRuleHistoryTables.selected (Done t (U q + 11 * U n)) q n j Rows InRange)).
Qed.
End Loaded.
End AguaLPendingRuleHistoryBatch.

Print Assumptions
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryWindow.limit
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryWindow.refl
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryWindow.join
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryWindow.widen
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryWindow.kept
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryWindow.stable_call
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryWindow.stable_frame
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryWindow.original_stable
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryWindow.carry
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryWindow.histories
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryAllocation.normal
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryAllocation.reached
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryAllocation.fresh
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryAllocation.appended
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryWriters.one
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryWriters.triple
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryWriters.five
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryWriters.outer
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryFire.read_code
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryFire.code
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryFire.tag
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryFire.read
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryFire.levels
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryFire.result
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryFire.fire
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistorySingle.original
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistorySingle.path
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistorySingle.fire_frame
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistorySingle.single
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryTables.head
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryTables.next
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryTables.prepend
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryTables.selected
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryTables.fields
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryTables.original
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryTables.earlier
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryTables.tail
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryTables.finished
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryTables.reusable
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryBatch.skip
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryBatch.paths
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryBatch.advance
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryBatch.batch
  ConLeche.AguaLPendingRuleHistories.AguaLPendingRuleHistoryBatch.selected.
