(** Unconditional preservation of Live, Published, and Stack across
    promote_new_consts. The occupied prefix of array 135 below CTL[128]
    supplies Fits on entry to promote_ci_list, is preserved at every
    step by promote_ci and the array-135 store, and discharges the
    Ready obligation for index_promoted without any Promoted or
    Originals assumption. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLProtectedArray
  AguaLProtectedControlCell AguaLEnvPromoteFrame AguaLEnvPromoteFlow AguaLEnvPromoteNew
  AguaLPendingRuleHistories AguaLPendingRuleRecursor AguaLPendingRuleBanks
  AguaLPendingRuleHeaders AguaLPendingRuleErase AguaLPendingRuleIndex
  AguaLPendingRuleIndexConsts AguaLPendingRuleIndexListCi AguaLPendingRuleIndexList
  AguaLPendingRuleIndexListStack AguaLPendingRuleRomCi AguaLPendingBasisWidth
  AguaLPendingTempListScratchIwParam AguaLAbiLayout AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaCheckerSourcePart041 AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaLArenaWriteRecordValue
  AguaLArenaPoolReadback AguaLFrontIdGet AguaLArenaPromotionList AguaLErecAllocMeaning
  AguaLErecInitializedPool AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLProtectedArray
  AguaLProtectedControlCell AguaLAbiLayout AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRulePromoteConsts.
Local Notation P := AguaCheckerSourceProgram.
Local Notation pool := AguaLEnvRecReadback.active.
Local Notation slot := (tier0 135).
Local Notation count := AguaLPendingRuleIndexListStack.count.
Local Notation write := AguaLPendingRuleIndexList.write.
Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.
Local Notation small := AguaLPendingRuleHistoryAllocation.reached.
Local Notation prev := AguaLPendingBasisWidth.pred.

Lemma count_check : controlProgramSafeb (W 128) AguaLPendingRuleIndexConsts.inside P = true.
Proof. vm_compute. reflexivity. Qed.

Definition index_safe f :=
  String.eqb f "index_promoted" || AguaLPendingRuleIndexListStack.safe f.

Lemma index_check :
  arrayProgramSafeb 135 index_safe P = true /\
  controlProgramSafeb (W 128) index_safe P = true.
Proof. vm_compute. split; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb ld64 bound set64
  exec invoke run abiFuelM.

Lemma count_ci k args m vs t :
  run P k "promote_ci" args m = Ok (vs,t) -> count t = count m.
Proof.
  intro Run.
  exact (call_control_preserved (W 128) AguaLPendingRuleIndexConsts.inside P k "promote_ci" args
    (State m (localsInit [])) vs (State t (localsInit []))
    (control_program_closed _ _ _ count_check) eq_refl
    (from_run _ _ _ _ _ _ Run)).
Qed.

Lemma index_same k args m vs t :
  run P k "index_promoted" args m = Ok (vs,t) ->
  count t = count m /\ words t slot = words m slot.
Proof.
  intro Run. split.
  - exact (call_control_preserved (W 128) index_safe P k "index_promoted" args
      (State m (localsInit [])) vs (State t (localsInit []))
      (control_program_closed _ _ _ (proj2 index_check)) eq_refl
      (from_run _ _ _ _ _ _ Run)).
  - exact (call_array_preserved 135 index_safe P k "index_promoted" args
      (State m (localsInit [])) vs (State t (localsInit []))
      (array_program_closed _ _ _ (proj1 index_check)) eq_refl
      (from_run _ _ _ _ _ _ Run) slot eq_refl).
Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation Fits := (AguaLPendingRuleHeaders.Fits input pins).
Local Notation Live := AguaLPendingRuleBanks.Live.
Local Notation Published := (AguaLPendingRuleRecursor.Published input pins).
Local Notation Stack := (AguaLPendingRuleIndexListStack.Stack input pins).
Local Notation take := (AguaLPendingRuleRomCi.call input pins).

Lemma keep_write a d x :
  PoolSmall a -> Keep (pool a) (write a d x).
Proof.
  intro Small. split.
  - unfold PoolSmall, write. rewrite size_set64. exact Small.
  - rewrite AguaLPendingRuleIndexList.prefix. intros i v Read. exact Read.
Qed.

Lemma write_stack a d x :
  PoolSmall a -> Stack a -> Fits a x ->
  bound d (words a slot) = true ->
  Stack (write a d x) /\ count (write a d x) = count a.
Proof.
  intros Small Old Good Bound.
  assert (Count : count (write a d x) = count a).
  { unfold count, write. exact (read_word_set64_other a slot (tier0 1) d x (W 128) ltac:(discriminate)). }
  split; [|exact Count].
  intros i q Range Read. rewrite Count in Range.
  pose proof (keep_write a d x Small) as Kept.
  destruct (X64Words.eqb d i) eqn:Eq.
  - apply X64Words.eqb_spec in Eq. subst i.
    unfold write in Read.
    rewrite (AguaLPendingRuleBanks.at_write a slot d x Bound) in Read.
    injection Read as Same. subst q.
    exact (AguaLPendingRuleHeaders.later input pins a (write a d x) x Kept Good).
  - apply X64Words.eqb_false in Eq.
    pose proof (AguaLPendingRuleBanks.earlier a slot d x i q Eq Read) as Earlier.
    exact (AguaLPendingRuleHeaders.later input pins a (write a d x) q Kept (Old i q Range Earlier)).
Qed.

Local Transparent ld64.
Theorem walk_stack fuel f d n m vs t :
  At "promote_ci_list" fuel (body AguaCheckerSourceFn1337) (State m (localsInit [f;d;n])) ->
  run P fuel "promote_ci_list" [f;d;n] m = Ok (vs,t) ->
  (U n = 0 \/ U d < U (count m)) ->
  U n <= U d + 1 ->
  Stack m ->
  Stack t /\ count t = count m.
Proof.
  revert f d n m vs t. induction fuel as [|k IH]; intros f d n m vs t Site Run Inside Room Old;
    destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingRuleIndexList.code
      (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final);
    [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1337 heap] in Site, Body.
  apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
  destruct (AguaLPendingRuleIndexList.guard input pins k _ f d n m sig last Site Body)
    as [[Done Zero]|(More & Path & Work)].
  - subst last. split; [exact Old|reflexivity].
  - assert (Pos : 0 < U n).
    { pose proof (prev n More). pose proof (U_range (sub n (W 1))). lia. }
    assert (InRange : U d < U (count m)) by lia.
    destruct (AguaLPendingRuleIndexList.load _ _ _ _ _ Work) as [p Read].
    destruct (AguaLPendingRuleRomCi.assign input pins "promote_ci_list" k _ _ _ _ _ _ p
      Path Work Read) as [Next Make].
    destruct (take _ _ _ _ _ _ _ _ _ Next Make)
      as (args & info & a & Args & Call & StoreSite & Store).
    cbn [evalArgs evalE setLoc locals localsInit nth Nat.eqb bind] in Args.
    injection Args as Eq. subst args. cbn [heap setLoc] in Call.
    pose proof (AguaLPendingRuleIndexList.constant _ _ _ _ _ Call) as Slots.
    pose proof (count_ci _ _ _ _ _ Call) as CountA.
    pose proof (AguaLPendingRuleIndexList.keep k "promote_ci" [f;p] m info a
      (small _ _ _ _ _ _ Next) eq_refl Call) as KeptA.
    assert (StackA : Stack a).
    { intros i q Range ReadA. rewrite CountA in Range. unfold ld64 in ReadA. rewrite Slots in ReadA.
      exact (AguaLPendingRuleHeaders.later input pins m a q KeptA (Old i q Range ReadA)). }
    assert (Head : Fits a (hd (W 0) info)).
    { refine (AguaLPendingRuleIndexListCi.promoted input pins k f p m info a _ (Old d p InRange Read) Call).
      exact (@Descend _ _ _ _ _ _ _ _ _ _ [f;p] _
        (@First _ _ _ _ _ _ _ _ _ Next) eq_refl AguaLPendingRuleRecursor.ci_code). }
    destruct (AguaLPendingRuleIndexList.put input pins _ _ _ _ _ StoreSite Store)
      as (Slot & TailSite & Tail).
    cbn [setLocs setLoc heap locals localsInit nth Nat.eqb hd tl] in Slot, TailSite, Tail.
    destruct (take _ _ _ _ _ _ _ _ _ TailSite Tail)
      as (args & replies & final & Values & Again & _ & End0).
    cbn [evalArgs evalE evalBin bind locals localsInit nth Nat.eqb hd tl] in Values.
    injection Values as Args. subst args.
    cbn [step evalArgs evalE bind] in End0. injection End0 as Signal Done. subst last.
    cbn [heap setLocs setLoc] in Again |- *.
    destruct (write_stack a d (hd (W 0) info) (proj1 KeptA) StackA Head Slot) as [Stack1 Count1].
    destruct (AguaLPendingRuleIndexList.descend d n Room More) as [NextRoom Below].
    destruct (IH f (sub d (W 1)) (sub n (W 1)) (write a d (hd (W 0) info)) replies final
      (@Descend _ _ _ _ _ _ _ _ _ _ [f;sub d (W 1);sub n (W 1)] _
        (@First _ _ _ _ _ _ _ _ _ TailSite) eq_refl AguaLPendingRuleIndexList.code)
      Again ltac:(rewrite Count1, CountA; lia) NextRoom Stack1) as [StackF CountF].
    split; [exact StackF|]. rewrite CountF, Count1, CountA. reflexivity.
Qed.

Lemma index_stack k stamp d n m vs t :
  PoolSmall m ->
  run P k "index_promoted" [stamp;d;n] m = Ok (vs,t) ->
  Stack m -> Stack t.
Proof.
  intros Small Run Old.
  destruct (index_same k [stamp;d;n] m vs t Run) as [CountEq SlotsEq].
  pose proof (preserved (pool m) k "index_promoted" [stamp;d;n]
    (State m (localsInit [])) vs (State t (localsInit [])) eq_refl
    (AguaLPendingRuleRecursor.initial m Small) (from_run _ _ _ _ _ _ Run)) as Kept.
  intros i q Range Read. rewrite CountEq in Range. unfold ld64 in Read. rewrite SlotsEq in Read.
  exact (AguaLPendingRuleHeaders.later input pins m t q Kept (Old i q Range Read)).
Qed.
Local Opaque ld64.

Local Ltac simplify H :=
  cbn [evalArgs evalE evalBin bind setLocs setLoc locals Nat.eqb hd tl heap] in H.

Lemma perform_stack k s r t :
  At "promote_new_consts" (Datatypes.S k) AguaLPendingRuleIndexConsts.calls s ->
  locals s 2 = count (heap s) ->
  U (locals s 3) <= U (locals s 2) ->
  step P (exec P k) AguaLPendingRuleIndexConsts.calls s = Ok (r,t) ->
  Live (heap s) -> Published (heap s) -> Stack (heap s) ->
  Live (heap t) /\ Published (heap t) /\ Stack (heap t).
Proof.
  intros Site Top Room Run Valid Known Stack0.
  unfold AguaLPendingRuleIndexConsts.calls in Site, Run.
  destruct (take _ _ _ _ _ _ _ _ _ Site Run)
    as (args & reply & u & Read & Erased & Next & Body).
  simplify Read. injection Read as Eq. subst args.
  destruct (AguaLPendingRuleErase.installed input pins k _ (heap s) reply u
    (small _ _ _ _ _ _ Site) Erased Valid Known) as [Live1 Pub1].
  pose proof (AguaLPendingRuleIndexListStack.erase input pins k _ (heap s) reply u
    (small _ _ _ _ _ _ Site) Stack0 Erased) as Stack1.
  pose proof (proj1 (AguaLPendingRuleIndexListStack.same k "erase_installed" _ (heap s) reply u
    eq_refl Erased)) as Count1.
  destruct (take _ _ _ _ _ _ _ _ _ Next Body)
    as (args & values & v & Args & Written & Later & Tail).
  pose proof Args as Original. simplify Args. injection Args as Eq. subst args.
  cbn [heap setLocs setLoc] in Written.
  assert (Enough : U (locals s 3) <= U (sub (locals s 2) (W 1)) + 1 /\
                   (U (locals s 3) = 0 \/ U (sub (locals s 2) (W 1)) < U (count u))).
  { destruct (X64Words.eqb (locals s 2) (W 0)) eqn:Zero.
    - apply X64Words.eqb_spec in Zero. rewrite Zero in Room.
      assert (Z0 : U (W 0) = 0) by (rewrite U_W; reflexivity).
      pose proof (U_range (locals s 3)). pose proof (U_range (sub (locals s 2) (W 1))). lia.
    - rewrite (prev _ Zero). rewrite Count1, <- Top. lia. }
  destruct (walk_stack k (W 4000000000) (sub (locals s 2) (W 1)) (locals s 3) u values v
    (@Descend _ _ _ _ _ _ _ _ _ _ _ _ (@First _ _ _ _ _ _ _ _ _ Next) Original
      AguaLPendingRuleIndexList.code)
    Written (proj2 Enough) (proj1 Enough) Stack1) as [Stack2 Count2].
  assert (Good : AguaLPendingRuleIndex.Ready input pins v (locals s 1)
                   (sub (locals s 2) (W 1)) (locals s 3)).
  { apply (AguaLPendingRuleIndexListStack.ready input pins v (locals s 1)
             (sub (locals s 2) (W 1)) (locals s 3) Stack2).
    - rewrite Count2, Count1, Top. reflexivity.
    - rewrite Count2, Count1, <- Top. exact Room. }
  destruct (AguaLPendingRuleIndexConsts.list_preserves input pins k _
    (State u (localsInit [])) values (State v (localsInit []))
    (small _ _ _ _ _ _ Next) (from_run _ _ _ _ _ _ Written) Live1 Pub1) as [Live2 Pub2].
  destruct (take _ _ _ _ _ _ _ _ _ Later Tail)
    as (args & indexed & w & Actual & Third & _ & End0).
  simplify Actual. injection Actual as Eq. subst args.
  cbn [step evalArgs evalE bind] in End0. injection End0 as Signal Done. subst t.
  destruct (AguaLPendingRuleIndex.preserve input pins k (locals s 1) (sub (locals s 2) (W 1))
    (locals s 3) v indexed w (small _ _ _ _ _ _ Later) Third Good Live2 Pub2) as [Live3 Pub3].
  exact (conj Live3 (conj Pub3 (index_stack k _ _ _ v indexed w (small _ _ _ _ _ _ Later) Third Stack2))).
Qed.

Lemma clamp_stack k s r t :
  At "promote_new_consts" (Datatypes.S k)
    (Seq AguaLPendingRuleIndexConsts.select AguaLPendingRuleIndexConsts.calls) s ->
  locals s 2 = count (heap s) ->
  locals s 3 = locals s 0 ->
  step P (exec P k)
    (Seq AguaLPendingRuleIndexConsts.select AguaLPendingRuleIndexConsts.calls) s = Ok (r,t) ->
  Live (heap s) -> Published (heap s) -> Stack (heap s) ->
  Live (heap t) /\ Published (heap t) /\ Stack (heap t).
Proof.
  intros Site Top Before Body Valid Known Stack0.
  set (mid := if U (locals s 2) <? U (locals s 0) then setLoc s 3 (locals s 2) else s).
  assert (Choice : step P (exec P k) AguaLPendingRuleIndexConsts.select s = Ok (Normal,mid)).
  { unfold AguaLPendingRuleIndexConsts.select, mid. cbn [step evalC evalCmp evalE bind].
    destruct (U (locals s 2) <? U (locals s 0)); reflexivity. }
  pose proof (@Second _ _ _ _ _ _ _ _ _ _ Site Choice) as More.
  pose proof (AguaLPendingRuleIndexConsts.next _ _ _ _ _ _ _ Body Choice) as Remaining.
  assert (Kept : heap mid = heap s).
  { unfold mid. destruct (U (locals s 2) <? U (locals s 0)); reflexivity. }
  assert (Height : locals mid 3 = AguaLPendingRuleIndexConsts.count (locals s 2) (locals s 0) /\
                   locals mid 2 = locals s 2).
  { unfold mid, AguaLPendingRuleIndexConsts.count.
    destruct (U (locals s 2) <? U (locals s 0)); split; first [reflexivity|exact Before]. }
  assert (Bound : U (locals mid 3) <= U (locals mid 2)).
  { destruct Height as [A B]. rewrite A, B, AguaLPendingRuleIndexConsts.count_min. lia. }
  assert (TopMid : locals mid 2 = count (heap mid)).
  { rewrite Kept, (proj2 Height). exact Top. }
  refine (perform_stack k mid r t More TopMid Bound Remaining _ _ _); rewrite Kept; assumption.
Qed.

Theorem consts fuel n stamp m vs t :
  At "promote_new_consts" fuel (body AguaCheckerSourceFn1350) (State m (localsInit [n;stamp])) ->
  run P fuel "promote_new_consts" [n;stamp] m = Ok (vs,t) ->
  Live m -> Published m -> Stack m ->
  Live t /\ Published t /\ Stack t.
Proof.
  intros Site Run Valid Known Stack0.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingRuleIndexConsts.code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body.
  apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
  cbn [heap] in Body. rewrite AguaLPendingRuleIndexConsts.actual in Site, Body.
  unfold AguaLPendingRuleIndexConsts.whole in Site, Body.
  set (s := State m (localsInit [n;stamp])) in Site, Body.
  destruct (X64Words.eqb n (W 0)) eqn:Zero.
  - assert (Done : step P (exec P k) AguaLPendingRuleIndexConsts.guard s = Ok (Returned [W 0],s)).
    { unfold AguaLPendingRuleIndexConsts.guard, s.
      cbn [step evalC evalCmp evalE evalArgs bind locals localsInit nth].
      rewrite Zero. reflexivity. }
    pose proof (AguaLPendingRuleIndexConsts.finish _ _ _ _ _ _ _ _ Body Done) as Exit.
    subst last. exact (conj Valid (conj Known Stack0)).
  - assert (Continue : step P (exec P k) AguaLPendingRuleIndexConsts.guard s = Ok (Normal,s)).
    { unfold AguaLPendingRuleIndexConsts.guard, s.
      cbn [step evalC evalCmp evalE bind locals localsInit nth].
      rewrite Zero. reflexivity. }
    pose proof (@Second _ _ _ _ _ _ _ _ _ _ Site Continue) as Path.
    pose proof (AguaLPendingRuleIndexConsts.next _ _ _ _ _ _ _ Body Continue) as Rest.
    destruct (AguaLPendingRuleIndexConsts.readable _ _ _ _ _ _ _ _ Rest) as [top Read].
    pose proof (front_id_ld64 _ _ _ _ Read) as TopEq.
    destruct (AguaLPendingRuleRomCi.assign input pins "promote_new_consts" k _ _ _ _ _ _ top
      Path Rest Read) as [Next Work].
    destruct (AguaLPendingRuleRomCi.assign input pins "promote_new_consts" k _ _ _ _ _ _ n
      Next Work eq_refl) as [There Tail].
    exact (clamp_stack k _ _ _ There (eq_sym TopEq) eq_refl Tail Valid Known Stack0).
Qed.

Theorem reached owner k outputs es s n stamp vs t :
  At owner (Datatypes.S k) (Call outputs "promote_new_consts" es) s ->
  evalArgs es s = Ok [n;stamp] ->
  invoke P (exec P k) "promote_new_consts" [n;stamp] s = Ok (vs,t) ->
  Live (heap s) -> Published (heap s) -> Stack (heap s) ->
  Live (heap t) /\ Published (heap t) /\ Stack (heap t).
Proof.
  intros Site Args Run.
  exact (consts k n stamp (heap s) vs (heap t)
    (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Site Args AguaLPendingRuleIndexConsts.code)
    (as_run _ _ _ _ _ _ Run)).
Qed.
End Loaded.
End AguaLPendingRulePromoteConsts.
Print Assumptions ConLeche.AguaLPendingRulePromoteConsts.AguaLPendingRulePromoteConsts.count_check
  ConLeche.AguaLPendingRulePromoteConsts.AguaLPendingRulePromoteConsts.index_check
  ConLeche.AguaLPendingRulePromoteConsts.AguaLPendingRulePromoteConsts.count_ci
  ConLeche.AguaLPendingRulePromoteConsts.AguaLPendingRulePromoteConsts.index_same
  ConLeche.AguaLPendingRulePromoteConsts.AguaLPendingRulePromoteConsts.walk_stack
  ConLeche.AguaLPendingRulePromoteConsts.AguaLPendingRulePromoteConsts.index_stack
  ConLeche.AguaLPendingRulePromoteConsts.AguaLPendingRulePromoteConsts.consts
  ConLeche.AguaLPendingRulePromoteConsts.AguaLPendingRulePromoteConsts.reached.
