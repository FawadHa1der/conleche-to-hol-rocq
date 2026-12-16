(** First use of the stamped memo after an actual reset. The frame for
    PIN[53] follows the real installation, sequential handoff, ordered
    prefix and scratch entry. No predicate on post-reset memo cells
    or pin contents is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import AguaLPendingInvariantFrames
  X64Words AguaL AguaLArenaMemory AguaLProtectedArray
  CachedState CachedLevels AguaLPendingWorker AguaLPendingCoreCalls AguaLPendingDecode
  AguaLPendingRichQueue AguaLPendingGuardIntegration
  AguaLArenaMemoRelation AguaLArenaNameLevelInvariant AguaLArenaLevelGraph
  AguaLArenaLevelPhysicalNodes AguaLIwReset AguaLIwResetGraph
  AguaLPreparedSourceRows AguaLInstallationCount AguaLInstallFoldOrdered
  AguaLPendingPinFrame AguaLPendingRange AguaLPendingPhaseB AguaLPendingVisits
  AguaLPendingReady AguaLPendingReadbackGrowth AguaLPendingLevelMemo
  AguaLPendingGuardOrigin AguaLPendingGuardStaged AguaLPendingLqReset
  AguaLPendingLqHistory AguaLPendingLqSlots AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLProtectedArray
  AguaLPendingWorker AguaLPendingCoreCalls AguaLPendingDecode AguaLPendingRichQueue
  AguaLArenaMemoRelation AguaLArenaNameLevelInvariant AguaLArenaLevelGraph
  AguaLArenaLevelPhysicalNodes AguaLIwReset AguaLPreparedSourceRows
  AguaLPendingPhaseB AguaLPendingVisits AguaLPendingReady
  AguaLPendingReadbackGrowth AguaLPendingLevelMemo AguaLPendingGuardOrigin
  AguaLPendingGuardStaged AguaLPendingLqReset.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLqEntry.

Local Opaque AguaCheckerSourceProgram exec invoke W U add mul preparedDecls
  iwResetMemory physicalLevelView.

Lemma cold_valid m names levels z :
  Cold m -> AguaLPendingLqSlots.Valid m names levels z.
Proof.
  intro C. destruct (cold_region m C) as (_ & Region & Dead).
  split; [exact Region|]. intros j Inside Live. exfalso. exact (Dead _ Inside Live).
Qed.
Lemma cold_entries m names levels z :
  Cold m -> Entries m names levels z.
Proof.
  intro C. exact (AguaLPendingLqSlots.entries _ _ _ _ (cold_valid _ _ _ _ C)).
Qed.

Lemma pin_call name k args s values t :
  AguaLPendingPinFrame.safe name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (values,t) ->
  pinned (heap t) = pinned (heap s).
Proof.
  intros Safe Call. unfold pinned, readWord.
  rewrite (call_array_preserved 128 AguaLPendingPinFrame.safe AguaCheckerSourceProgram k
    name args s values t (array_program_closed _ _ _ AguaLPendingPinFrame.checked)
    Safe Call (tier0 128) eq_refl). reflexivity.
Qed.

Lemma pin_install lo hi v m result final :
  AguaLInstallFoldOrdered.Ordered AguaCheckerSourceProgram "install_decl_step"
    lo hi v m result final -> pinned final = pinned m.
Proof.
  intro Order. induction Order as [index acc start|
    index limit acc initial fuel start values mid result last Before Heap Call Tail IH].
  - reflexivity.
  - rewrite IH,(pin_call "install_decl_step" _ _ _ _ _ eq_refl Call),Heap. reflexivity.
Qed.

Lemma pin_start input user levels base m count :
  Prepared input user levels base m count ->
  pinned (heap (pendingState m count)) = pinned base.
Proof.
  intros (names & lists & graph & ds & k & signal & first & last &
    _ & _ & _ & _ & Rows & _ & _ & _ & _ & _ & Heap & EndHeap & Run).
  subst base.
  destruct (AguaLInstallationCount.traversal k first signal last
    (List.length (preparedDecls user)) (proj1 Rows) Run)
    as (pv & pins & acc & folded & replies & compacted & Intern & _ & _ & Order & _ & Pack & Last).
  assert (Seed : pinned (heap (pendingState m count)) = pinned m).
  { unfold pendingState. destruct (X64Words.eqb (globals m 10) (W 0)); reflexivity. }
  rewrite Seed, <- EndHeap, Last.
  change (pinned (heap compacted) = pinned (heap first)).
  exact (eq_trans (pin_call "par_compact" _ _ _ _ _ eq_refl Pack)
    (eq_trans (pin_install _ _ _ _ _ _ Order) (pin_call "intern_all_pins" _ _ _ _ _ eq_refl Intern))).
Qed.

Lemma pin_prefix tag lo hi m t :
  AguaLPendingRange.Ordered tag lo hi m t -> pinned t = pinned m.
Proof.
  intro Order. induction Order as [index initial|
    index limit initial fuel start returned middle final Before Small Heap Item Tail IH].
  - reflexivity.
  - rewrite IH,(pin_call "check_pending" _ _ _ _ _ eq_refl Item),Heap. reflexivity.
Qed.

Theorem pin_entry input user levels base m count last j pc v g k s t :
  Prepared input user levels base m count ->
  Visit m count last j pc v g k s t ->
  pinned (iwResetMemory (heap s)) = pinned base.
Proof.
  intros Ready (tag & start & middle & evs & entered & dvs & dropped &
    _ & Prefix & _ & Enter & _ & _ & Place & _).
  assert (Same : pinned (iwResetMemory (heap s)) = pinned (heap s)).
  { unfold pinned,readWord. rewrite (AguaLIwResetGraph.arrays _ (tier0 128)
      ltac:(discriminate)). reflexivity. }
  rewrite Same. subst s. change (pinned (heap entered) = pinned base).
  exact (eq_trans (pin_call "scratch_enter" _ _ _ _ _ eq_refl Enter)
    (eq_trans (pin_prefix _ _ _ _ _ Prefix) (pin_start _ _ _ _ _ _ Ready))).
Qed.

Lemma reset_growth levels base later m :
  Extends levels base later m ->
  Extends levels base later (iwResetMemory m).
Proof.
  intros (old & names & lists & more & graph & target & State & Now &
    Lists & More & Expressions & Graph & Grow).
  exists old,names,lists,more,graph,target.
  exact (conj State (conj (AguaLPendingInvariantFrames.reset _ _ _ Now)
    (conj Lists (conj (AguaLIwResetGraph.universe_graph _ _ More)
    (conj Expressions (conj (AguaLIwResetGraph.expression_graph _ _ Graph) Grow)))))).
Qed.

(** Discharge PreparedAt at worker entry, before the first infer. The
    only remaining memo premise bounds the old generation at the actual
    scratch_drop. The earlier graph extension is a separate obligation. *)
Theorem initial input user levels base m count last j pc v g k s t :
  Prepared input user levels base m count ->
  RowsAt levels base (preparedDecls user) pc ->
  Visit m count last j pc v g k s t ->
  exists fuel before ws after,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "scratch_drop" [] before = Ok (ws,after) /\
    Stable (heap after) (iwResetMemory (heap s)) /\
    Advance (heap before) (iwResetMemory (heap s)) /\
    (Bounded (heap before) ->
      let ready := iwResetMemory (heap s) in
      Cold ready /\
      (forall K V codec VR, MemoRelation K V schema codec VR ready (fun _ => None)) /\
      forall later, Extends levels base later (heap s) ->
        exists names, PreparedAt levels base ready later names /\
          AguaLPendingLqSlots.Valid ready names later (pinned ready)).
Proof.
  intros Ready Rows Event.
  destruct (AguaLPendingLqHistory.clear_at_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Ready Rows Event) as (fuel & before & ws & after & Drop & Frame & Next & Reset).
  exists fuel,before,ws,after. split; [exact Drop|]. split; [exact Frame|].
  split; [exact Next|]. intro Bound.
  pose proof (Reset Bound) as C. split; [exact C|]. split.
  - intros K V codec VR. exact (AguaLPendingLqReset.empty K V codec VR _ C).
  - intros later Growth. pose proof (reset_growth _ _ _ _ Growth) as Step.
    destruct (observed _ _ _ _ Step) as (names & lists & graph & State & _).
    pose proof (pin_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready Event) as Pin.
    exists names. split; [|exact (cold_valid _ _ _ _ C)].
    exact (conj Step (conj State (conj Pin (cold_entries _ _ _ _ C)))).
Qed.

(** This relation can be strengthened by additional, independent caches.
    The worker receives precisely the two physical expression arguments
    required by the infer calls, plus live EREC and the stamped LQ slots. *)
Definition Relation levels base m s :=
  CachedLevels.Valid s /\
  exists later names, PreparedAt levels base m later names /\
    AguaLPendingLqSlots.Valid m names later (pinned m).

Theorem worker input user levels base m count last j pc entry v g k s t :
  Prepared input user levels base m count ->
  RowsAt levels base (preparedDecls user) pc ->
  at_position (preparedDecls user) pc entry ->
  Visit m count last j pc v g k s t ->
  exists fuel before ws after,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "scratch_drop" [] before = Ok (ws,after) /\
    Stable (heap after) (iwResetMemory (heap s)) /\
    Advance (heap before) (iwResetMemory (heap s)) /\
    (Bounded (heap before) -> forall later, Extends levels base later (heap s) ->
      Inv (AguaLPendingGuardIntegration.Tracked (Relation levels base) g (vg pc))
        PhysicalExpr entry (vg pc) (iwResetMemory (heap s)) CachedState.empty).
Proof.
  intros Ready Rows Position Event.
  destruct (initial _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready Rows Event)
    as (fuel & before & ws & after & Drop & Frame & Clear & Reset).
  exists fuel,before,ws,after. split; [exact Drop|]. split; [exact Frame|].
  split; [exact Clear|]. intros Bound later Growth.
  apply AguaLPendingGuardIntegration.keep.
  - exact (AguaLPendingGuardIntegration.initial _ _ _ _ _ _ _ _ _ _ Event).
  - apply (AguaLPendingReady.start _ _ _ _ _ _ _ (Relation levels base) Rows Position Growth).
    split; [exact CachedLevels.empty_valid|].
    exists later. exact (proj2 (proj2 (Reset Bound)) later Growth).
Qed.
End AguaLPendingLqEntry.
Print Assumptions AguaLPendingLqEntry.pin_entry AguaLPendingLqEntry.reset_growth
  AguaLPendingLqEntry.initial AguaLPendingLqEntry.worker.
