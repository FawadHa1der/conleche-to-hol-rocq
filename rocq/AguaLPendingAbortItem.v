(** In the pending item, bounds errors and scratch management cannot
    produce a tagged abort. The inner call receives visibility first
    and the group pointer second, from the heap after scratch_enter. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLDriverErrorObservation AguaLCheckerVerdictData AguaLNoVerdict
  AguaLPendingItem AguaLPendingAbortRange AguaCheckerSourceProgram AguaCheckerSourcePart007.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLDriverErrorObservation
  AguaLPendingItem AguaLPendingAbortRange.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingAbortItem.

Lemma scratch_calls f :
  f = "scratch_enter" \/ f = "scratch_drop" -> In f nvFns.
Proof.
  intro Member. apply (proj1 (AguaLNoVerdict.contains_spec nvFns f)).
  destruct Member as [Same|Same]; subst f; vm_compute; reflexivity.
Qed.

Local Opaque AguaCheckerSourceProgram nvFns.
Lemma scratch_error k f s code :
  f = "scratch_enter" \/ f = "scratch_drop" ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    f [] s = Error (Aborted code) -> checker_error_tag code = W 0.
Proof.
  intros Scratch Call.
  exact (AguaLNoVerdict.invoke_nv AguaCheckerSourceProgram nvFns k f [] s _
    AguaLNoVerdict.checker_closed (scratch_calls f Scratch) Call).
Qed.

Lemma read_error m a i e : ld64 m a i = Error e -> e = OutOfBounds.
Proof.
  unfold ld64, checked. destruct (getZ (words m a) (U i)); intro Failure;
    [discriminate|injection Failure as Same; symmetry; exact Same].
Qed.

Definition FailedGroup fuel index tag initial code :=
  exists k evs entered group visibility,
    fuel = Datatypes.S k /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) "scratch_enter" []
      (State initial (localsInit [index;tag])) = Ok (evs,entered) /\
    ld64 (heap entered) (tier0 137) (mul (W 3) index) = Ok group /\
    ld64 (heap entered) (tier0 137) (add (mul (W 3) index) (W 2)) = Ok visibility /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_value_group" [visibility;group]
      (setLoc (setLoc (setLocs entered [4%nat] evs) 2 group) 3 visibility) =
        Error (Aborted code).

Local Opaque U W add mul ld64.
Theorem check_failure fuel index tag start code :
  checker_error_tag code <> W 0 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_pending" [index;tag] start = Error (Aborted code) ->
  FailedGroup fuel index tag (heap start) code.
Proof.
  intros Tagged Call. pose proof (abort_body _ _ _ _ _ _ _ pending_lookup Call) as Run.
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Run.
  set (entry := State (heap start) (localsInit [index;tag])) in *.
  cbn [AguaCheckerSourceFn0225 body step evalE evalC evalCmp evalArgs evalBin bind] in Run.
  assert (Arg : locals entry 0 = index) by reflexivity. rewrite Arg in Run.
  destruct (U (W 4611686018427387904) <=? U index) eqn:Guard;
    cbn [step evalE evalArgs bind] in Run.
  { exfalso. apply (nonzero code Tagged). injection Run as Cause. symmetry. exact Cause. }
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "scratch_enter" [] entry) as [[evs entered]|err] eqn:Enter;
    cbn [step evalE evalBin bind] in Run.
  2: { injection Run as Cause. subst err. exfalso. apply Tagged.
       exact (scratch_error _ _ _ _ (or_introl eq_refl) Enter). }
  set (ready := setLocs entered [4%nat] evs) in *.
  assert (Index : locals ready 0 = index).
  { change (locals entered 0 = index).
    rewrite (@invoke_locals _ _ _ _ _ _ _ Enter). exact Arg. }
  assert (Before : heap ready = heap entered) by reflexivity.
  rewrite Index, Before in Run.
  destruct (ld64 (heap entered) (tier0 137) (mul (W 3) index)) as [group|err] eqn:Group;
    cbn [step evalE evalBin bind] in Run.
  2: { pose proof (read_error _ _ _ _ Group) as Bounds. subst err. discriminate. }
  set (first := setLoc ready 2 group) in *.
  assert (Again : locals first 0 = index) by exact Index.
  assert (Unchanged : heap first = heap entered) by reflexivity.
  rewrite Again, Unchanged in Run.
  destruct (ld64 (heap entered) (tier0 137) (add (mul (W 3) index) (W 2))) as [visibility|err] eqn:Visibility;
    cbn [step evalE evalArgs bind] in Run.
  2: { pose proof (read_error _ _ _ _ Visibility) as Bounds. subst err. discriminate. }
  set (both := setLoc first 3 visibility) in *.
  assert (Third : locals both 3 = visibility) by reflexivity.
  assert (Second : locals both 2 = group) by reflexivity.
  rewrite Third, Second in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "check_value_group" [visibility;group] both) as [[cvs checkedState]|err] eqn:Check;
    cbn [step evalE evalArgs bind] in Run.
  - destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "scratch_drop" [] (setLocs checkedState [4%nat] cvs)) as [[dvs dropped]|err] eqn:Drop;
      cbn [step evalE evalArgs bind] in Run; [discriminate|].
    injection Run as Cause. subst err. exfalso. apply Tagged.
    exact (scratch_error _ _ _ _ (or_intror eq_refl) Drop).
  - injection Run as Cause. subst err.
    exists k,evs,entered,group,visibility.
    exact (conj eq_refl (conj Enter (conj Group (conj Visibility Check)))).
Qed.

End AguaLPendingAbortItem.
Print Assumptions AguaLPendingAbortItem.check_failure.
