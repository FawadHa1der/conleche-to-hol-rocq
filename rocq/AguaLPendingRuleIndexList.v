(** Written pointers are taken from the actual promote_ci result. Earlier
    slots and their EREC headers must survive all subsequent iterations.
    Only entries with a nonzero descending stamp require an input history. *)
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
  AguaCheckerSourcePart038 AguaCheckerSourcePart041 AguaLPendingRuleIndexListCi.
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
Module AguaLPendingRuleIndexList.
Local Notation P := AguaCheckerSourceProgram.
Local Notation pool := AguaLEnvRecReadback.active.
Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.
Local Notation initial := AguaLPendingRuleRecursor.initial.
Local Notation reached := AguaLPendingRuleHistoryAllocation.reached.
Local Opaque AguaCheckerSourceProgram W U add sub abiFuelM exec invoke run ld64 bound set64 X64Words.eqb.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.


Local Notation back := AguaLPendingRuleIndex.back.
Local Notation advance := AguaLPendingRuleIndex.advance.
Local Notation start := AguaLPendingRuleIndex.start.
Local Notation prev := AguaLPendingBasisWidth.pred.
Local Notation slot := (tier0 135).

Lemma code : lookup P "promote_ci_list" = Some AguaCheckerSourceFn1337.
Proof. reflexivity. Qed.

Definition nested f := negb (String.eqb f "promote_ci_list") &&
  AguaLPendingRuleIndexConsts.inside f.
Lemma checked : arrayProgramSafeb 135 nested P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma constant k args m vs t :
  run P k "promote_ci" args m = Ok (vs,t) -> words t slot = words m slot.
Proof.
  intro Run.
  exact (call_array_preserved 135 nested P k "promote_ci" args
    (State m (localsInit [])) vs (State t (localsInit []))
    (array_program_closed _ _ _ checked) eq_refl
    (from_run _ _ _ _ _ _ Run) slot eq_refl).
Qed.
Lemma keep k f args m vs t :
  PoolSmall m -> AguaLEnvPromoteNew.driver f = true ->
  run P k f args m = Ok (vs,t) -> Keep (pool m) t.
Proof.
  intros Small Member Run.
  exact (AguaLEnvPromoteFlow.walks _ _ _ AguaLEnvPromoteNew.driver_check
    AguaLEnvPromoteNew.record_handles (pool m) k f args (State m (localsInit [])) vs
    (State t (localsInit [])) Member (initial _ Small) (from_run _ _ _ _ _ _ Run)).
Qed.

Definition write m d p := set64 m slot d p.
Lemma prefix m d p : pool (write m d p) = pool m.
Proof.
  unfold write,AguaLEnvRecReadback.active.
  rewrite read_word_set64_other by discriminate.
  rewrite AguaLArenaWriteRecord.words_set64_other by discriminate. reflexivity.
Qed.

Lemma less d n j :
  U n <= U d + 1 -> X64Words.eqb n (W 0) = false ->
  0 <= j < U (sub n (W 1)) -> d <> back (sub d (W 1)) j.
Proof.
  intros Room More Index. rewrite (prev _ More) in Index.
  rewrite advance. unfold back. intro Equal. apply (f_equal U) in Equal.
  rewrite U_W,Z.mod_small in Equal by (pose proof (U_range d);lia). lia.
Qed.

Lemma descend d n :
  U n <= U d + 1 -> X64Words.eqb n (W 0) = false ->
  U (sub n (W 1)) <= U (sub d (W 1)) + 1 /\
  (U (sub n (W 1)) = 0 \/ U (sub d (W 1)) < U d).
Proof.
  intros Room More. pose proof (U_range (sub n (W 1))). pose proof (prev _ More).
  destruct (X64Words.eqb d (W 0)) eqn:Test.
  - apply X64Words.eqb_spec in Test. rewrite Test in Room.
    assert (Zero : U (W 0) = 0) by (rewrite U_W;reflexivity).
    pose proof (U_range (sub d (W 1))). lia.
  - rewrite (prev _ Test). lia.
Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation Fits := (AguaLPendingRuleHeaders.Fits input pins).
Local Notation Ready := (AguaLPendingRuleIndex.Ready input pins).
Local Notation Live := AguaLPendingRuleBanks.Live.
Local Notation Published := (AguaLPendingRuleRecursor.Published input pins).

Definition Output m t stamp d n :=
  (forall q v, U n = 0 \/ U d < U q -> ld64 t slot q = Ok v -> ld64 m slot q = Ok v) /\
  Ready t stamp d n.

Local Transparent ld64.
Lemma tail_ready m a stamp d n p :
  Ready m stamp d n -> U n <= U d + 1 -> X64Words.eqb n (W 0) = false ->
  words a slot = words m slot -> Keep (pool m) a ->
  Ready (write a d p) (sub stamp (W 1)) (sub d (W 1)) (sub n (W 1)).
Proof.
  intros Initial Room More Slots Prior q (j & Range & Visible & Read).
  pose proof (less d n j Room More Range) as Diff.
  pose proof (AguaLPendingRuleBanks.earlier a slot d p _ q Diff Read) as Earlier.
  unfold ld64 in Earlier. rewrite Slots in Earlier.
  assert (Fits0 : Fits m q).
  { apply (Initial q). exists (j+1). rewrite (prev _ More) in Range.
    rewrite advance in Visible,Earlier. split;[lia|exact (conj Visible Earlier)]. }
  apply (AguaLPendingRuleHeaders.later input pins m (write a d p) q);[|exact Fits0].
  split.
  - unfold PoolSmall,write. rewrite size_set64. exact (proj1 Prior).
  - rewrite prefix. exact (proj2 Prior).
Qed.

Lemma combine m a t stamp d n p :
  U n <= U d + 1 -> X64Words.eqb n (W 0) = false ->
  words a slot = words m slot ->
  bound d (words a slot) = true ->
  (stamp <> W 0 -> Fits a p) ->
  Keep (pool (write a d p)) t ->
  Output (write a d p) t (sub stamp (W 1)) (sub d (W 1)) (sub n (W 1)) ->
  Output m t stamp d n.
Proof.
  intros Room More Slots Bound Head Kept [Same Tail].
  destruct (descend _ _ Room More) as [_ Below].
  pose proof (prev _ More) as Dec. pose proof (U_range (sub n (W 1))).
  rewrite prefix in Kept. split.
  - intros q v Later Read. specialize (Same q v ltac:(lia) Read).
    assert (Diff : d <> q) by (intro Eq;subst q;lia).
    pose proof (AguaLPendingRuleBanks.earlier a slot d p q v Diff Same) as Original.
    unfold ld64 in Original. rewrite Slots in Original. exact Original.
  - intros q (j & Range & Visible & Read).
    destruct (Z.eq_dec j 0) as [Zero|Positive].
    + subst j. rewrite start in Visible,Read.
      specialize (Same d q Below Read).
      pose proof (AguaLPendingRuleBanks.at_write a slot d p Bound) as Here.
      unfold write in Same. rewrite Here in Same. injection Same as Eq. subst q.
      exact (AguaLPendingRuleHeaders.later input pins a t p Kept (Head Visible)).
    + apply (Tail q). exists (j-1). split;[lia|].
      rewrite !advance. replace (j-1+1) with j by lia. exact (conj Visible Read).
Qed.
Local Opaque ld64.

Lemma guard k rest f d n m r t :
  let s := State m (localsInit [f;d;n]) in
  let g := Ite (Compare AguaL.Eq (Var 2) (Const (W 0))) (Return [Const (W 0)]) Skip in
  At "promote_ci_list" (Datatypes.S k) (Seq g rest) s ->
  step P (exec P k) (Seq g rest) s = Ok (r,t) ->
  (t = s /\ n = W 0) \/
  (X64Words.eqb n (W 0) = false /\
   At "promote_ci_list" (Datatypes.S k) rest s /\
   step P (exec P k) rest s = Ok (r,t)).
Proof.
  cbv zeta. intros Site Run.
  cbn [step evalC evalCmp evalArgs evalE bind locals localsInit nth] in Run.
  destruct (X64Words.eqb n (W 0)) eqn:E;cbn [bind step evalArgs evalE] in Run.
  - injection Run as Signal Done. subst t. left. split;[reflexivity|].
    now apply X64Words.eqb_spec in E.
  - right. split;[first [exact E|reflexivity]|]. split;[|exact Run].
    refine (@Second _ _ _ _ _ _ _ _ _ _ Site _).
    cbn [step evalC evalCmp evalE bind locals localsInit nth]. rewrite E. reflexivity.
Qed.

Lemma load k rest s r t :
  step P (exec P k) (Seq (Assign 5 (Ld64 135 (Var 1))) rest) s = Ok (r,t) ->
  exists p, ld64 (heap s) slot (locals s 1) = Ok p.
Proof.
  cbn [step evalE bind]. destruct (ld64 (heap s) slot (locals s 1)) as [p|err].
  - intros _. exists p. reflexivity.
  - discriminate.
Qed.

Lemma put k rest s r t :
  At "promote_ci_list" (Datatypes.S k) (Seq (St64 135 (Var 1) (Var 3)) rest) s ->
  step P (exec P k) (Seq (St64 135 (Var 1) (Var 3)) rest) s = Ok (r,t) ->
  let mid := State (write (heap s) (locals s 1) (locals s 3)) (locals s) in
  bound (locals s 1) (words (heap s) slot) = true /\
  At "promote_ci_list" (Datatypes.S k) rest mid /\
  step P (exec P k) rest mid = Ok (r,t).
Proof.
  intros Site Run. cbv zeta. cbn [step evalE bind] in Run.
  destruct (bound (locals s 1) (words (heap s) slot)) eqn:E;
    cbn [bind] in Run;[|discriminate].
  split;[first [exact E|reflexivity]|]. split;[|exact Run].
  refine (@Second _ _ _ _ _ _ _ _ _ _ Site _).
  cbn [step evalE bind]. rewrite E. reflexivity.
Qed.

Local Notation take := (AguaLPendingRuleRomCi.call input pins).

Theorem walk fuel f d n m vs t stamp :
  U n <= U d + 1 ->
  At "promote_ci_list" fuel (body AguaCheckerSourceFn1337) (State m (localsInit [f;d;n])) ->
  run P fuel "promote_ci_list" [f;d;n] m = Ok (vs,t) ->
  Ready m stamp d n -> Output m t stamp d n.
Proof.
  revert f d n m vs t stamp. induction fuel as [|k IH];intros f d n m vs t stamp Room Site Run Input;
    destruct (@invoke_body _ _ _ _ _ _ _ _ code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final);[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1337 heap] in Site,Body.
  apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
  destruct (guard k _ f d n m sig last Site Body)
    as [[Done Zero]|(More & Path & Work)].
  - subst last. split;[intros q v _ Read; exact Read|exact Input].
  - destruct (load _ _ _ _ _ Work) as [p Read].
    destruct (AguaLPendingRuleRomCi.assign input pins "promote_ci_list" k _ _ _ _ _ _ p
      Path Work Read) as [Next Make].
    destruct (take _ _ _ _ _ _ _ _ _ Next Make)
      as (args & info & a & Args & Call & StoreSite & Store).
    cbn [evalArgs evalE setLoc locals localsInit nth Nat.eqb bind] in Args.
    injection Args as Eq. subst args. cbn [heap setLoc] in Call.
    pose proof (constant _ _ _ _ _ Call) as Slots.
    pose proof (keep k "promote_ci" [f;p] m info a
      (reached _ _ _ _ _ _ Next) eq_refl Call) as Old.
    assert (Head : stamp <> W 0 -> Fits a (hd (W 0) info)).
    { intro Visible.
      assert (Prior : Fits m p).
      { apply (Input p). exists 0. rewrite !start. split;[|exact (conj Visible Read)].
        pose proof (prev _ More). pose proof (U_range (sub n (W 1))). lia. }
      refine (AguaLPendingRuleIndexListCi.promoted input pins k f p m info a _ Prior Call).
      exact (@Descend _ _ _ _ _ _ _ _ _ _ [f;p] _
        (@First _ _ _ _ _ _ _ _ _ Next) eq_refl AguaLPendingRuleRecursor.ci_code). }
    destruct (put _ _ _ _ _ StoreSite Store) as (Slot & TailSite & Tail).
    cbn [setLocs setLoc heap locals localsInit nth Nat.eqb hd tl] in Slot,TailSite,Tail.
    destruct (take _ _ _ _ _ _ _ _ _ TailSite Tail)
      as (args & replies & final & Values & Again & _ & End0).
    cbn [evalArgs evalE evalBin bind locals localsInit nth Nat.eqb hd tl] in Values.
    injection Values as Args. subst args.
    cbn [step evalArgs evalE bind] in End0. injection End0 as Signal Done. subst last.
    cbn [heap setLocs setLoc] in Again |- *.
    set (x := hd (W 0) info) in *.
    set (m1 := write a d x) in *.
    apply (combine m a final stamp d n x Room More Slots Slot Head).
    + exact (keep k "promote_ci_list" _ m1 replies final
        (reached _ _ _ _ _ _ TailSite) eq_refl Again).
    + refine (IH f (sub d (W 1)) (sub n (W 1)) m1 replies final (sub stamp (W 1))
        (proj1 (descend d n Room More)) _ Again
        (tail_ready m a stamp d n x Input Room More Slots Old)).
      exact (@Descend _ _ _ _ _ _ _ _ _ _ [f;sub d (W 1);sub n (W 1)] _
        (@First _ _ _ _ _ _ _ _ _ TailSite) eq_refl code).
Qed.

Definition Originals := forall k es s d n stamp vs t,
  At "promote_new_consts" (Datatypes.S k) (Call [4%nat] "promote_ci_list" es) s ->
  stamp = locals s 1 ->
  evalArgs es s = Ok [W 4000000000;d;n] ->
  U n <= U d + 1 ->
  run P k "promote_ci_list" [W 4000000000;d;n] (heap s) = Ok (vs,t) ->
  Ready (heap s) stamp d n.

Theorem generated : Originals -> AguaLPendingRuleIndexConsts.Promoted input pins.
Proof.
  intros Source k es s d n stamp vs t Site Stamp Args Room Run.
  exact (proj2 (walk k (W 4000000000) d n (heap s) vs t stamp Room
    (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Site Args code) Run
    (Source k es s d n stamp vs t Site Stamp Args Room Run))).
Qed.

Theorem reached_consts owner k outputs es s n stamp vs t :
  Originals ->
  At owner (Datatypes.S k) (Call outputs "promote_new_consts" es) s ->
  evalArgs es s = Ok [n;stamp] ->
  invoke P (exec P k) "promote_new_consts" [n;stamp] s = Ok (vs,t) ->
  Live (heap s) -> Published (heap s) -> Live (heap t) /\ Published (heap t).
Proof.
  intro Source.
  exact (AguaLPendingRuleIndexConsts.reached input pins owner k outputs es s n stamp vs t
    (generated Source)).
Qed.
End Loaded.
End AguaLPendingRuleIndexList.
Print Assumptions ConLeche.AguaLPendingRuleIndexList.AguaLPendingRuleIndexList.code
  ConLeche.AguaLPendingRuleIndexList.AguaLPendingRuleIndexList.checked
  ConLeche.AguaLPendingRuleIndexList.AguaLPendingRuleIndexList.constant
  ConLeche.AguaLPendingRuleIndexList.AguaLPendingRuleIndexList.keep
  ConLeche.AguaLPendingRuleIndexList.AguaLPendingRuleIndexList.prefix
  ConLeche.AguaLPendingRuleIndexList.AguaLPendingRuleIndexList.less
  ConLeche.AguaLPendingRuleIndexList.AguaLPendingRuleIndexList.descend
  ConLeche.AguaLPendingRuleIndexList.AguaLPendingRuleIndexList.tail_ready
  ConLeche.AguaLPendingRuleIndexList.AguaLPendingRuleIndexList.combine
  ConLeche.AguaLPendingRuleIndexList.AguaLPendingRuleIndexList.guard
  ConLeche.AguaLPendingRuleIndexList.AguaLPendingRuleIndexList.load
  ConLeche.AguaLPendingRuleIndexList.AguaLPendingRuleIndexList.put
  ConLeche.AguaLPendingRuleIndexList.AguaLPendingRuleIndexList.walk
  ConLeche.AguaLPendingRuleIndexList.AguaLPendingRuleIndexList.generated
  ConLeche.AguaLPendingRuleIndexList.AguaLPendingRuleIndexList.reached_consts.
