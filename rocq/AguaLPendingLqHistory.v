(** A nonempty installation finishes in scratch_drop on both install arms.
    Compaction and the sequential handoff preserve the LQ table. Every
    subsequent worker takes the table left by the preceding scratch_drop. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool
  Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaProtectedMemos AguaLProtectedArray AguaLInstallFoldOrdered
  AguaLInstallStepSuffix AguaLInstallationCount AguaLPreparedSourceRows
  AguaLPendingSome AguaLPendingCompact AguaLPendingPhaseB AguaLPendingRange
  AguaLPendingItem AguaLPendingVisits AguaLPendingReady
  AguaLIwReset AguaLPendingLevelMemo AguaLPendingLqReset
  AguaCheckerSourceProgram AguaCheckerSourcePart026 AguaCheckerInstallDeclGuard.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaProtectedMemos AguaLProtectedArray AguaLPreparedSourceRows
  AguaLPendingPhaseB AguaLPendingItem AguaLPendingVisits AguaLPendingReady
  AguaLIwReset AguaLPendingLevelMemo AguaLPendingLqReset.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLqHistory.

Lemma none_code :
  lookup AguaCheckerSourceProgram "is_none" = Some AguaCheckerSourceFn0861.
Proof. reflexivity. Qed.
Lemma compact_safe :
  arrayProgramSafeb 105 AguaLPendingCompact.compact AguaCheckerSourceProgram = true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram invoke exec W U add mul sub preparedDecls.

Definition Dropped m :=
  exists k before ws after,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "scratch_drop" [] before = Ok (ws,after) /\ m = heap after.

(** is_none only changes local 3 before tbl_grown. Neither its value
    nor the arguments to promote_new are needed to identify the last call. *)
Lemma none_drop fuel v next nt s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "is_none" [v;next;nt] s = Ok (values,t) -> Dropped (heap t).
Proof.
  intro Call. destruct (@invoke_body _ _ _ _ _ _ _ _ none_code Call)
    as (sig & last & Body & _ & Final).
  subst t. destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body.
  cbn [body AguaCheckerSourceFn0861 step evalArgs evalE evalC evalCmp bind
    locals setLoc localsInit nth Nat.eqb] in Body.
  destruct (Z.leb (U v) (U next)); cbn [step evalArgs evalE evalBin bind] in Body.
  all: match type of Body with
  | context [invoke _ ?interp "tbl_grown" ?args ?start] =>
    destruct (invoke AguaCheckerSourceProgram interp "tbl_grown" args start)
      as [[tables grown]|err] eqn:Tables; cbn [bind step evalArgs evalE] in Body;
      [|discriminate]
  end.
  all: match type of Body with
  | context [invoke _ ?interp "promote_new" ?args ?start] =>
    destruct (invoke AguaCheckerSourceProgram interp "promote_new" args start)
      as [[copies copied]|err] eqn:Copies; cbn [bind step evalArgs evalE] in Body;
      [|discriminate]
  end.
  all: destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "scratch_drop" [] (setLocs copied [5%nat] copies))
    as [[ws after]|err] eqn:Drop; cbn [step evalArgs evalE bind] in Body; [|discriminate].
  all: injection Body as Signal Last; subst last;
    exists k,(setLocs copied [5%nat] copies),ws,after; exact (conj Drop eq_refl).
Qed.

Lemma some_drop fuel i v next nt g s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "is_some" [i;v;next;nt;g] s = Ok (values,t) -> Dropped (heap t).
Proof.
  intro Call. destruct (AguaLPendingSome.execution _ _ _ _ _ _ _ _ _ Call)
    as (_ & _ & k & tables & grown & pointers & promoted & pushed & copies & copied &
        ws & after & _ & _ & _ & _ & _ & _ & Drop & Final).
  exists k,(setLocs copied [7] copies),ws,after. exact (conj Drop Final).
Qed.

Lemma declaration fuel i v s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_decl_step" [i;v] s = Ok (values,t) -> Dropped (heap t).
Proof.
  intro Call. destruct (checker_install_decl_guard _ _ _ _ _ _ Call)
    as (k & guardStart & checked & middle & actionStart & returned & done &
        _ & _ & _ & _ & _ & Install & _ & Final & _).
  destruct (AguaLInstallStepSuffix.execution _ _ _ _ _ _ Install)
    as (n & counts & counted & flushes & flushed & scratch & opened & results &
        action & replies & endState & _ & _ & _ & _ & _ & _ & _ & Done & Branch).
  rewrite Final,Done. destruct Branch as [[_ Immediate]|[_ Deferred]].
  - exact (none_drop _ _ _ _ _ _ _ Immediate).
  - exact (some_drop _ _ _ _ _ _ _ _ _ Deferred).
Qed.

Lemma installed lo hi v m result final :
  AguaLInstallFoldOrdered.Ordered AguaCheckerSourceProgram "install_decl_step"
    lo hi v m result final ->
  (lo = hi /\ m = final) \/ Dropped final.
Proof.
  intro Order. induction Order as [index acc start|
    index limit acc initial fuel start values mid result last Before Heap Call Tail IH].
  - left. split;reflexivity.
  - right. destruct IH as [[_ Final]|Done]; [rewrite <- Final|exact Done].
    exact (declaration _ _ _ _ _ _ Call).
Qed.

Lemma packed k args s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "par_compact" args s = Ok (values,t) -> Stable (heap s) (heap t).
Proof.
  intro Call.
  pose proof (call_array_preserved 105 AguaLPendingCompact.compact AguaCheckerSourceProgram k
    "par_compact" args s values t (array_program_closed _ _ _ compact_safe)
    eq_refl Call (tier0 105) eq_refl) as Array.
  pose proof (call_array_preserved 1 AguaLPendingCompact.compact AguaCheckerSourceProgram k
    "par_compact" args s values t (array_program_closed _ _ _ (proj2 AguaLPendingCompact.compact_safe))
    eq_refl Call (tier0 1) eq_refl) as Ctl.
  split; [exact Array|]. unfold readWord. rewrite Ctl. split;reflexivity.
Qed.

Lemma seeded m count : Stable m (heap (pendingState m count)).
Proof. unfold pendingState. destruct (X64Words.eqb (globals m 10) (W 0)); repeat split;reflexivity. Qed.

Definition Prior m := exists after, Dropped after /\ Stable after m.
Lemma prior_frame m t : Prior m -> Stable m t -> Prior t.
Proof.
  intros (after & D & F) G. exists after. exact (conj D (compose _ _ _ F G)).
Qed.

Lemma prepared_end input user levels base m count pc :
  Prepared input user levels base m count ->
  RowsAt levels base (preparedDecls user) pc ->
  Prior (heap (pendingState m count)).
Proof.
  intros (names & lists & graph & ds & k & signal & first & last &
    _ & _ & _ & _ & Rows & _ & _ & _ & _ & _ & Heap & EndHeap & Run)
    (d & raw & Found & _).
  subst base.
  destruct (AguaLInstallationCount.traversal k first signal last
    (List.length (preparedDecls user)) (proj1 Rows) Run)
    as (pv & pinned & acc & folded & replies & compacted & _ & _ & _ & Order & _ & Pack & Last).
  destruct (installed _ _ _ _ _ _ Order) as [[Zero _]|Drop].
  - destruct (preparedDecls user) as [|a rest] eqn:ListAt.
    + rewrite nth_error_nil in Found. discriminate.
    + discriminate Zero.
  - exists (heap folded). split; [exact Drop|].
    apply (compose _ m _); [|apply seeded]. rewrite <- EndHeap, Last.
    exact (packed _ _ _ _ _ Pack).
Qed.

Lemma prefix_end tag lo hi initial final :
  AguaLPendingRange.Ordered tag lo hi initial final ->
  initial = final \/ Dropped final.
Proof.
  intro Order. induction Order as [index m|
    index limit initial fuel start returned middle final Before Small Heap Item Tail IH].
  - left. reflexivity.
  - right. destruct IH as [Same|Done]; [rewrite <- Same|exact Done].
    destruct (item_exact _ _ _ _ _ _ Item) as
      (_ & _ & n & _ & _ & evs & entered & g & v & cvs & checkedState & dvs & dropped &
        _ & _ & _ & _ & Drop & Last).
    exists n,(setLocs checkedState [4] cvs),dvs,dropped. exact (conj Drop Last).
Qed.

Theorem visit input user levels base m count last j pc v g k s t :
  Prepared input user levels base m count ->
  RowsAt levels base (preparedDecls user) pc ->
  Visit m count last j pc v g k s t ->
  Prior (iwResetMemory (heap s)).
Proof.
  intros Ready Rows (tag & start & middle & evs & entered & dvs & dropped &
    _ & Prefix & _ & Enter & _ & _ & Place & _).
  subst s.
  assert (Previous : Prior (heap start)).
  { destruct (prefix_end _ _ _ _ _ Prefix) as [Initial|Later].
    - rewrite <- Initial. exact (prepared_end _ _ _ _ _ _ _ Ready Rows).
    - exists (heap start). exact (conj Later (unchanged _)). }
  exact (prior_frame _ _ (prior_frame _ _ Previous (enter _ _ _ _ Enter)) (iw_frame (heap entered))).
Qed.

(** This exposes the old generation where it existed before the last
    real drop. The safety premise says nothing about the cleared table. *)
Theorem clear_at_entry input user levels base m count last j pc v g k s t :
  Prepared input user levels base m count ->
  RowsAt levels base (preparedDecls user) pc ->
  Visit m count last j pc v g k s t ->
  exists fuel before ws after,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "scratch_drop" [] before = Ok (ws,after) /\
    Stable (heap after) (iwResetMemory (heap s)) /\
    Advance (heap before) (iwResetMemory (heap s)) /\
    (Bounded (heap before) -> Cold (iwResetMemory (heap s))).
Proof.
  intros Ready Rows Event.
  destruct (visit _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready Rows Event)
    as (out & (fuel & before & ws & after & Call & Same) & Frame).
  subst out. exists fuel,before,ws,after. split; [exact Call|]. split; [exact Frame|].
  pose proof (advance_frame _ _ _ (drop _ _ _ _ Call) Frame) as Reset.
  exact (conj Reset (advance_cold _ _ Reset)).
Qed.
End AguaLPendingLqHistory.
Print Assumptions AguaLPendingLqHistory.prepared_end
  AguaLPendingLqHistory.visit AguaLPendingLqHistory.clear_at_entry.
