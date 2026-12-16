(** Queue origin without a parser premise. Reconstruct the initial
    zero count and the actual limit of the installation fold. Retain
    the phase B arguments even if an EREC decode is unavailable. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLAbiLayout
  AguaLAbiInitialHeap AguaLFrontIdGet AguaLPresizeFrame AguaLDriverPhases
  AguaCheckerTable AguaCheckerSourceProgram AguaCheckerPresizePrefix
  AguaCheckerEntryFrontendCalls AguaCheckerEntryAfterFrontend
  AguaLPendingDecode AguaLPendingReads AguaLPendingLoaded AguaLPendingMarker
  AguaLPendingDriver AguaLPendingPhaseB AguaLPendingSomeFrame
  AguaLPendingOriginStep AguaLPendingOriginFold.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLAbiLayout
  AguaLAbiInitialHeap AguaLPresizeFrame AguaLDriverPhases
  AguaLPendingDecode AguaLPendingReads AguaLPendingMarker
  AguaLPendingDriver AguaLPendingPhaseB AguaLPendingSomeFrame
  AguaLPendingOriginStep AguaLPendingOriginFold.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingOriginDriver.

Local Opaque AguaCheckerSourceProgram exec invoke U W abiFuelM marker checkerTable
  checkerArenaTail checkerAfterFrontend checkerAfterPreparation.

Definition Pristine input pins m :=
  AguaLPendingReads.records m = AguaLPendingReads.records (initialHeap checkerTable input pins) /\
  AguaLPendingDecode.pendCount m = 0%nat.

Lemma presized input pins mode value m :
  HeaderFrame [tier0 5;tier0 28;tier0 30]
    (setGlobal (initialHeap checkerTable input pins) mode value) m ->
  Pristine input pins m.
Proof.
  intro Frame.
  assert (Outside : ~In (tier0 137) [tier0 5;tier0 28;tier0 30]).
  { intros [E|[E|[E|[]]]]; discriminate E. }
  assert (Control : ~In (tier0 1) [tier0 5;tier0 28;tier0 30]).
  { intros [E|[E|[E|[]]]]; discriminate E. }
  split.
  - exact (header_other Frame (tier0 137) Outside).
  - unfold AguaLPendingDecode.pendCount, readWord.
    rewrite (header_other Frame (tier0 1) Control).
    exact (@AguaLPendingDecode.count _ _
      (AguaLPendingLoaded.loaded checkerTable input pins mode value)).
Qed.

Lemma kept name k args s values t input pins :
  AguaLPendingSomeFrame.unchanged name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (values,t) ->
  Pristine input pins (heap s) -> Pristine input pins (heap t).
Proof.
  intros Safe Call Before.
  destruct (AguaLPendingSomeFrame.unchanged_call name k args s values t Safe Call)
    as [Count Array].
  unfold Pristine. rewrite Array, Count. exact Before.
Qed.

Definition Called m g v :=
  exists k s values after,
    records (heap s) = records m /\ erecP (heap s) = erecP m /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_value_group" [v;g] s = Ok (values,after).

Lemma position_call m j g i v :
  Stored m j g i v -> ReadAt m j -> Called m g v.
Proof.
  intros (G & _ & V) (h & w & k & s & values & after & H & L & Frame & Pool & Call).
  rewrite G in H. rewrite V in L.
  injection H as Hg. injection L as Lw. subst h w.
  exists k,s,values,after. exact (conj Frame (conj Pool Call)).
Qed.

Definition Positions m count :=
  exists k s pinned pinValues limit acc folded,
    abiFuelM = Datatypes.S k /\ pendCount (heap s) = 0 /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "intern_all_pins" [] s = Ok (pinValues,pinned) /\
    ld64 (heap pinned) (tier0 67) (W 0) = Ok limit /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_fold_go" [W 0;limit;W 0] (setLoc (setLocs pinned [2%nat] pinValues) 3 limit)
      = Ok ([acc],folded) /\
    pendCount m = Z.to_nat (U count) /\
    OrderedSlots m (Z.to_nat (U limit)) /\
    (forall final, PendingRun m count final ->
      forall j g i v, j < Z.to_nat (U count) -> Stored m j g i v -> Called m g v).

(** Project the list head directly. Generic constructor injection can
    normalize the representation of a 64-bit word before it projects. *)
Lemma marker_distinct m n :
  pending m n -> marker n <> W 1.
Proof.
  intros [_ Small] Same.
  pose proof (proj1 (marker_spec n Small)) as Value.
  assert (High : (U (marker n) <? halfModulus)%Z = false).
  { apply Z.ltb_ge. rewrite Value. clear - n. pose proof (U_range n). lia. }
  rewrite Same, one_low in High. discriminate.
Qed.

Lemma marker_list_distinct m n :
  pending m n -> [marker n] <> [W 1].
Proof.
  intros Count Eq.
  exact (marker_distinct m n Count (f_equal (List.hd (W 0)) Eq)).
Qed.

Theorem positions input pins m count :
  Handoff input pins m count -> Positions m count.
Proof.
  intros [Phase [_ [Header Small]]].
  pose proof (marker_list_distinct m count (conj Header Small)) as Accepted.
  unfold phaseA in Phase.
  destruct (checker_arena_entry _ _ _ _ _ _ _ _ Phase)
    as (_ & _ & k & sig & last & next & Fuel & Values & Final & _ & Frame & _ & Arena).
  destruct (checker_entry_frontend_calls _ _ _ _ Arena)
    as (pinValues & pinned & preludeValues & prelude & frontValues & front &
        PinRun & PreludeRun & FrontRun & Front).
  assert (Signal : retVal sig <> [W 1]) by (rewrite <- Values; exact Accepted).
  destruct (checker_after_frontend_success k (setLocs front [1%nat] frontValues) sig last Signal Front)
    as (_ & preparedValues & prepared & Prepare & Rest).
  pose proof (presized input pins _ _ (heap next) Frame) as Start.
  pose proof (kept "intern_reserved_pins" _ _ _ _ _ input pins eq_refl PinRun Start) as PinOK.
  pose proof (kept "builtin_prelude" _ _ _ _ _ input pins eq_refl PreludeRun PinOK) as PreOK.
  pose proof (kept "front_run" _ _ _ _ _ input pins eq_refl FrontRun PreOK) as FrontOK.
  destruct (kept "prepare_prelude" _ _ _ _ _ input pins eq_refl Prepare FrontOK)
    as [_ Zero].
  destruct (proj1 (AguaLPendingMarker.tail _ _ _ _ Rest))
    as (ps & ready & limit & acc & folded & packed & compacted & Intern & Read & Fold &
        Order & Compact & EndState).
  pose proof (unchanged_call "intern_all_pins" _ _ _ _ _ eq_refl Intern) as [Initial _].
  pose proof (unchanged_call "par_compact" _ _ _ _ _ eq_refl Compact) as Kept.
  exists k,(setLocs prepared [2%nat] preparedValues),ready,ps,limit,acc,folded.
  split; [exact Fuel|]. split; [exact Zero|]. split; [exact Intern|].
  split; [exact Read|]. split; [exact Fold|]. split.
  - unfold pendCount. rewrite (AguaLFrontIdGet.front_id_ld64 _ _ _ _ Header). reflexivity.
  - split.
    + rewrite Final, EndState. apply (same_slots (heap folded)); [exact Kept|].
      apply (from_empty _ _ _ _ Order).
      * rewrite Z2Nat.id by exact (proj1 (U_range limit)). exact (proj2 (U_range limit)).
      * exact (eq_trans Initial Zero).
    + intros final Run j g i v Inside Entry.
      destruct (pending_reads _ _ _ Run) as [_ [_ Calls]].
      exact (position_call _ _ _ _ _ Entry (Calls j Inside)).
Qed.

Corollary completed_positions input pins :
  CompletedPending input pins <->
  exists m count final, Handoff input pins m count /\ Positions m count /\ PendingRun m count final.
Proof.
  split.
  - intros (m & count & final & Hand & Run). exists m,count,final.
    exact (conj Hand (conj (positions _ _ _ _ Hand) Run)).
  - intros (m & count & final & Hand & _ & Run). exists m,count,final. exact (conj Hand Run).
Qed.

End AguaLPendingOriginDriver.
Print Assumptions AguaLPendingOriginDriver.completed_positions.
