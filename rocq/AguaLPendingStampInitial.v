(** Stamp bounds at phase A and strict staleness at a nonempty handoff.
    The last install step on either arm ends with the actual scratch_drop.
    Its input bound comes from execution of the preceding calls, including
    any immediate checking work in install_step_go. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith
  Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLAbiInitialHeap
  AguaLAbiLayout AguaLDriverPhases AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaSlots AguaLPresizeLoaded AguaLPresizeFrame AguaLFrontIdGet
  AguaLInstallFoldOrdered AguaLInstallStepSuffix AguaLPendingSome
  AguaLPendingArms AguaLPendingSomeFrame AguaLPendingDecode AguaLPendingMarker
  AguaLPendingDriver AguaLPendingOriginDriver AguaLPendingPhaseB
  AguaLPendingLevelMemo AguaLPendingLqReset AguaLPendingLqHistory
  AguaLPendingStampCalls AguaCheckerSourceProgram AguaCheckerTable
  AguaCheckerModeCode AguaCheckerPresizePrefix AguaCheckerEntryFrontendCalls
  AguaCheckerEntryAfterFrontend AguaCheckerInstallDeclGuard.
Import ListNotations X64Words AguaL AguaLStage AguaLAbiInitialHeap
  AguaLAbiLayout AguaLDriverPhases AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaSlots AguaLPresizeLoaded AguaLPresizeFrame AguaLInstallFoldOrdered
  AguaLPendingDecode AguaLPendingMarker AguaLPendingDriver AguaLPendingPhaseB
  AguaLPendingLevelMemo AguaLPendingLqReset.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingStampInitial.

Local Opaque AguaCheckerSourceProgram checkerTable abiFuelM checkerArenaTail
  checkerAfterFrontend checkerAfterPreparation W U add sub mul exec invoke marker.

Lemma initial table input pins mode value :
  Bounded (setGlobal (initialHeap table input pins) mode value).
Proof.
  set (m := setGlobal (initialHeap table input pins) mode value).
  assert (Zero : forall a i, readWord m (tier0 a) i = W 0).
  { intros a i. unfold m, initialHeap, readWord. apply load_heap_zero. }
  assert (Stamp : memoStamp schema m = W 1).
  { unfold memoStamp. rewrite Zero. exact zero_add_one. }
  split.
  - rewrite Zero, Stamp, zero_unsigned, one_unsigned. lia.
  - intros j _. unfold memoSlotStamp. rewrite Zero, Stamp, zero_unsigned, one_unsigned. lia.
Qed.

(** This bound also holds if phase A returned a rejection code. *)
Lemma phase input pins values m :
  phaseA input pins = Ok (values,m) -> Bounded m.
Proof.
  intro Phase. unfold phaseA, run in Phase.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram abiFuelM)
    "check_a" [W 0] (State (setGlobal (initialHeap checkerTable input pins)
      checkerMode (W 3)) (localsInit []))) as [[vs t]|err] eqn:Call;
    cbn [bind] in Phase; [|discriminate].
  injection Phase as _ Heap. subst m.
  exact (AguaLPendingStampCalls.invoke_safe "check_a" _ _ _ _ _ eq_refl Call
    (initial checkerTable input pins checkerMode (W 3))).
Qed.

Theorem handoff input pins m count :
  Handoff input pins m count -> Bounded m.
Proof. intros [Phase _]. exact (phase _ _ _ _ Phase). Qed.

Lemma presized input pins mode value m :
  HeaderFrame [tier0 5;tier0 28;tier0 30]
    (setGlobal (initialHeap checkerTable input pins) mode value) m ->
  Bounded m.
Proof.
  intro Frame.
  assert (Outside : ~In (tier0 105) [tier0 5;tier0 28;tier0 30]).
  { intros [E|[E|[E|[]]]]; discriminate E. }
  assert (Control : ~In (tier0 1) [tier0 5;tier0 28;tier0 30]).
  { intros [E|[E|[E|[]]]]; discriminate E. }
  apply (bounded_frame (setGlobal (initialHeap checkerTable input pins) mode value)).
  - split; [exact (header_other Frame _ Outside)|].
    unfold readWord. rewrite (header_other Frame _ Control). split; reflexivity.
  - exact (initial checkerTable input pins mode value).
Qed.

Lemma immediate fuel v next nt s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "is_none" [v;next;nt] s = Ok (values,t) ->
  Bounded (heap s) -> Cold (heap t).
Proof.
  intros Call Bound.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingArms.none_lookup Call)
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll, AguaLPendingArms.entry in Body.
  set (start := AguaLPendingArms.ready (heap s) v next nt) in *.
  assert (AtStart : Bounded (heap start)).
  { unfold start, AguaLPendingArms.ready. destruct (Z.leb (U v) (U next)); exact Bound. }
  cbn [AguaLPendingArms.tail step evalArgs evalE bind] in Body.
  match type of Body with
  | context [invoke _ ?interp "tbl_grown" ?args ?st] =>
    destruct (invoke AguaCheckerSourceProgram interp "tbl_grown" args st)
      as [[tables grown]|err] eqn:Tables;
      cbn [bind step evalArgs evalE] in Body; [|discriminate]
  end.
  match type of Body with
  | context [invoke _ ?interp "promote_new" ?args ?st] =>
    destruct (invoke AguaCheckerSourceProgram interp "promote_new" args st)
      as [[copies copied]|err] eqn:Copies;
      cbn [bind step evalArgs evalE] in Body; [|discriminate]
  end.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "scratch_drop" [] (setLocs copied [5] copies))
    as [[ws after]|err] eqn:Drop; cbn [step evalArgs evalE bind] in Body; [|discriminate].
  injection Body as Signal Last. subst last t.
  pose proof (AguaLPendingStampCalls.invoke_safe "tbl_grown" _ _ _ _ _ eq_refl Tables AtStart)
    as AtTable.
  exact (advance_cold _ _ (drop _ _ _ _ Drop)
    (AguaLPendingStampCalls.invoke_safe "promote_new" _ _ _ _ _ eq_refl Copies AtTable)).
Qed.

Lemma deferred fuel i v next nt g s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "is_some" [i;v;next;nt;g] s = Ok (values,t) ->
  Bounded (heap s) -> Cold (heap t).
Proof.
  intros Call Bound.
  destruct (AguaLPendingSome.execution _ _ _ _ _ _ _ _ _ Call)
    as (_ & _ & k & tables & grown & pointers & promoted & pushed & copies & copied &
        ws & after & _ & Tables & Promote & Push & _ & Copies & Drop & Final).
  assert (Start : Bounded (heap (AguaLPendingSome.afterGrowth (heap s) i v next nt g))).
  { unfold AguaLPendingSome.afterGrowth. destruct (Z.leb (U v) (U next)); exact Bound. }
  pose proof (AguaLPendingStampCalls.invoke_safe "tbl_grown" _ _ _ _ _ eq_refl Tables Start)
    as AtTable.
  pose proof (AguaLPendingStampCalls.invoke_safe "promote_vg" _ _ _ _ _ eq_refl Promote AtTable)
    as AtGroup.
  pose proof (AguaLPendingStampCalls.invoke_safe "pend_push" _ _ _ _ _ eq_refl Push AtGroup)
    as AtPush.
  rewrite Final. exact (advance_cold _ _ (drop _ _ _ _ Drop)
    (AguaLPendingStampCalls.invoke_safe "promote_new" _ _ _ _ _ eq_refl Copies AtPush)).
Qed.

Lemma declaration fuel i v s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_decl_step" [i;v] s = Ok (values,t) ->
  Bounded (heap s) -> Cold (heap t).
Proof.
  intros Call Bound. destruct (checker_install_decl_guard _ _ _ _ _ _ Call)
    as (k & guardStart & checked & middle & actionStart & returned & done &
        _ & Start & Guard & _ & Middle & Install & _ & Final & _).
  assert (AtStart : Bounded (heap actionStart)).
  { rewrite Middle. apply (AguaLPendingStampCalls.invoke_safe "and_pin_ok" _ _ _ _ _
      eq_refl Guard). rewrite Start. exact Bound. }
  destruct (AguaLInstallStepSuffix.execution _ _ _ _ _ _ Install)
    as (n & counts & counted & flushes & flushed & scratch & opened & results &
        action & replies & endState & _ & Count & Flush & Scratch & Go & _ & _ & Done & Branch).
  pose proof (AguaLPendingStampCalls.invoke_safe "tbl_cnt" _ _ _ _ _ eq_refl Count AtStart)
    as AtCount.
  pose proof (AguaLPendingStampCalls.invoke_safe "flush_caches" _ _ _ _ _ eq_refl Flush AtCount)
    as AtFlush.
  pose proof (AguaLPendingStampCalls.invoke_safe "scratch_enter" _ _ _ _ _ eq_refl Scratch AtFlush)
    as AtEntry.
  pose proof (AguaLPendingStampCalls.invoke_safe "install_step_go" _ _ _ _ _ eq_refl Go AtEntry)
    as AtAction.
  rewrite Final, Done. destruct Branch as [[_ Direct]|[_ Enqueue]].
  - exact (immediate _ _ _ _ _ _ _ Direct AtAction).
  - exact (deferred _ _ _ _ _ _ _ _ _ Enqueue AtAction).
Qed.

Lemma installed lo hi v m result final :
  Ordered AguaCheckerSourceProgram "install_decl_step" lo hi v m result final ->
  Bounded m -> m = final \/ Cold final.
Proof.
  intro Order. induction Order as [index acc start|
    index limit acc start fuel first values mid answer last Before Heap Call Tail IH];
    intro Bound.
  - left. reflexivity.
  - rewrite <- Heap in Bound.
    pose proof (declaration _ _ _ _ _ _ Call Bound) as Cleared.
    destruct (IH (region_bounded _ (proj1 (proj2 (cold_region _ Cleared))))) as [Same|Done].
    + right. rewrite <- Same. exact Cleared.
    + right. exact Done.
Qed.

(** Recover the same installation as the handoff from the phase-A prefix.
    A nonzero pending count excludes the empty fold. *)
Theorem cold input pins m count :
  Handoff input pins m count -> 0 < Z.to_nat (U count) -> Cold m.
Proof.
  intros [Phase [_ Pending]] Positive.
  pose proof (AguaLPendingOriginDriver.marker_list_distinct m count Pending) as Accepted.
  unfold phaseA in Phase.
  destruct (checker_arena_entry input pins checkerMode (W 3) abiFuelM
    [W 0] [marker count] m Phase)
    as (_ & _ & k & sig & last & next & _ & Values & Final & _ & Frame & _ & Arena).
  destruct (checker_entry_frontend_calls _ _ _ _ Arena)
    as (pinValues & pinnedState & preludeValues & prelude & frontValues & front &
        PinRun & PreludeRun & FrontRun & Front).
  assert (Signal : retVal sig <> [W 1]) by (rewrite <- Values; exact Accepted).
  destruct (checker_after_frontend_success k (setLocs front [1] frontValues) sig last Signal Front)
    as (_ & preparedValues & prepared & Prepare & Rest).
  pose proof (presized _ _ _ _ _ Frame) as Initial.
  pose proof (AguaLPendingStampCalls.invoke_safe "intern_reserved_pins" _ _ _ _ _
    eq_refl PinRun Initial) as AtReserve.
  pose proof (AguaLPendingStampCalls.invoke_safe "builtin_prelude" _ _ _ _ _
    eq_refl PreludeRun AtReserve) as AtPrelude.
  pose proof (AguaLPendingStampCalls.invoke_safe "front_run" _ _ _ _ _
    eq_refl FrontRun AtPrelude) as AtFront.
  pose proof (AguaLPendingStampCalls.invoke_safe "prepare_prelude" _ _ _ _ _
    eq_refl Prepare AtFront) as AtPrepare.
  destruct (proj1 (AguaLPendingMarker.tail _ _ _ _ Rest))
    as (ps & ready & limit & acc & folded & packed & compacted & Intern & _ & _ &
        Order & Compact & EndState).
  pose proof (AguaLPendingStampCalls.invoke_safe "intern_all_pins" _ _ _ _ _
    eq_refl Intern AtPrepare) as AtPins.
  destruct (installed _ _ _ _ _ _ Order AtPins) as [Empty|Done].
  - pose proof (AguaLPendingOriginDriver.presized _ _ _ _ _ Frame) as Start.
    pose proof (AguaLPendingOriginDriver.kept "intern_reserved_pins" _ _ _ _ _ input pins
      eq_refl PinRun Start) as PinOK.
    pose proof (AguaLPendingOriginDriver.kept "builtin_prelude" _ _ _ _ _ input pins
      eq_refl PreludeRun PinOK) as PreOK.
    pose proof (AguaLPendingOriginDriver.kept "front_run" _ _ _ _ _ input pins
      eq_refl FrontRun PreOK) as FrontOK.
    destruct (AguaLPendingOriginDriver.kept "prepare_prelude" _ _ _ _ _ input pins
      eq_refl Prepare FrontOK) as [_ Zero].
    destruct (AguaLPendingSomeFrame.unchanged_call "intern_all_pins" _ _ _ _ _ eq_refl Intern)
      as [Before _].
    destruct (AguaLPendingSomeFrame.unchanged_call "par_compact" _ _ _ _ _ eq_refl Compact)
      as [After _].
    cbn [heap setLocs setLoc] in Before, After.
    assert (Count : pendCount m = Z.to_nat (U count)).
    { unfold pendCount. rewrite (AguaLFrontIdGet.front_id_ld64 _ _ _ _ (proj1 Pending)).
      reflexivity. }
    rewrite Final, EndState in Count. cbn [heap setLocs setLoc] in Count.
    rewrite After, <- Empty, Before, Zero in Count. lia.
  - rewrite Final, EndState.
    exact (cold_frame _ _ (AguaLPendingLqHistory.packed _ _ _ _ _ Compact) Done).
Qed.

Corollary seeded_cold input pins m count :
  Handoff input pins m count -> 0 < Z.to_nat (U count) ->
  Cold (heap (pendingState m count)).
Proof.
  intros Hand Positive.
  exact (cold_frame _ _ (AguaLPendingLqHistory.seeded m count)
    (cold _ _ _ _ Hand Positive)).
Qed.

End AguaLPendingStampInitial.
Print Assumptions AguaLPendingStampInitial.phase AguaLPendingStampInitial.handoff
  AguaLPendingStampInitial.declaration AguaLPendingStampInitial.cold
  AguaLPendingStampInitial.seeded_cold.
