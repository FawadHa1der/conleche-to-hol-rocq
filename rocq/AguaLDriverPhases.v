(** Relate the driver's observable words directly to the original L
    entry functions, before inlining and after the dispatch fuel step.
    The second phase uses the first phase's returned heap and high-bit
    marker. No hypothesis asserts success of either call. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLModeDispatch AguaLStatementContract
  AguaLAbiLayout AguaLAbiInitialHeap AguaLAbiSequential AguaLDriverSource
  AguaCheckerTable AguaCheckerSourceProgram AguaCheckerModeCode AguaCheckerModeSource
  AguaCheckerCallExecution AguaCheckerCompleteDriverExecution AguaCheckerDriverAcceptance
  AguaLDriverObservation AguaLNumericChecker AguaLDriverErrorObservation.
Import ListNotations X64Words X64 AguaLModeDispatch AguaLStatementContract
  AguaLAbiLayout AguaLAbiInitialHeap AguaLAbiSequential AguaLDriverSource
  AguaLDriverObservation AguaLNumericChecker AguaLDriverErrorObservation.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDriverPhases.

Definition phaseA input pins :=
  AguaL.run AguaCheckerSourceProgram abiFuelM "check_a" [W 0]
    (AguaL.setGlobal (initialHeap checkerTable input pins) checkerMode (W 3)).
Definition phaseB high m :=
  AguaL.run AguaCheckerSourceProgram abiFuelM "check_b" []
    (seqMem m 8 9 11 240 241 242 132 (W 0) high).
Definition phases input pins := DriverResult (phaseA input pins) phaseB.

Local Opaque abiFuel abiFuelM AguaCheckerSourceProgram checkerTable AguaL.run.
Lemma first_dispatch input pins :
  checkerDriverFirst input pins = AguaL.mapResult firstResult (phaseA input pins).
Proof.
  unfold checkerDriverFirst. rewrite <- checker_source_fuel.
  exact (checker_mode3_dispatch abiFuelM (initialHeap checkerTable input pins)).
Qed.

Lemma second_dispatch high m :
  checkerDriverSecond high m = AguaL.mapResult firstResult (phaseB high m).
Proof.
  unfold checkerDriverSecond, phaseB. rewrite <- checker_source_fuel.
  unfold seqMem. apply checker_mode2_dispatch.
Qed.

Local Opaque phaseA phaseB checkerDriverFirst checkerDriverSecond.
Theorem dispatch input pins :
  checkerDriverResult input pins = AguaL.mapResult firstResult (phases input pins).
Proof.
  unfold checkerDriverResult, phases. rewrite first_dispatch.
  destruct (phaseA input pins) as [[vs m]|e]; [|reflexivity].
  cbn [DriverResult AguaL.mapResult AguaL.bind firstResult hd].
  destruct (Z.ltb (U (hd (W 0) vs)) halfModulus); [reflexivity|apply second_dispatch].
Qed.

(** The dispatch projection discards the unused result words. Prove
    explicitly that this observation keeps the complete error and the
    successful heap, even if the original vector is empty. *)
Lemma success r w m :
  (exists vs, AguaL.mapResult firstResult r = AguaL.Ok (vs,m) /\ hd (W 0) vs = w) <->
  (exists vs, r = AguaL.Ok (vs,m) /\ hd (W 0) vs = w).
Proof.
  destruct r as [[values heap]|e].
  - cbn [AguaL.mapResult AguaL.bind firstResult].
    split; intros [vs [Result Word]]; injection Result as Same Heap; subst vs m.
    + exists values. exact (conj eq_refl Word).
    + exists [hd (W 0) values]. exact (conj eq_refl Word).
  - split; intros [vs [Result _]]; discriminate.
Qed.

Lemma failure r e :
  AguaL.mapResult firstResult r = AguaL.Error e <-> r = AguaL.Error e.
Proof.
  destruct r as [[vs m]|err]; [split; discriminate|split; trivial].
Qed.

Theorem checker_phases_accept input pins :
  CheckerDriverSourceAccepts input pins <->
  exists vs m, phases input pins = AguaL.Ok (vs,m) /\ hd (W 0) vs = checkerAccept.
Proof.
  rewrite source_acceptance_result, dispatch. split; intros (vs & m & Run & Word).
  - destruct (proj1 (success _ _ m) (ex_intro _ vs (conj Run Word))) as [ws Result].
    exists ws,m. exact Result.
  - destruct (proj2 (success _ _ m) (ex_intro _ vs (conj Run Word))) as [ws Result].
    exists ws,m. exact Result.
Qed.

Theorem checker_phases_error input pins e :
  CheckerDriverSourceError input pins e <-> phases input pins = AguaL.Error e.
Proof. rewrite source_error_result, dispatch. apply failure. Qed.

Definition PhaseObservation input pins d :=
  ((regs d RDX = W 0 /\ regs d RAX = checkerAccept) <->
   (regs d RDX <> W 1 /\ exists vs m, phases input pins = AguaL.Ok (vs,m) /\
     hd (W 0) vs = checkerAccept)) /\
  (forall code, (regs d RDX = W 2 /\ regs d RAX = code) <->
   (regs d RDX <> W 1 /\ exists e, phases input pins = AguaL.Error e /\
     e <> AguaL.OutOfFuel /\ errorCode e = code)).

Theorem phase_observation bias base size ip pp sp input pins initial target s :
  CheckerReturn bias base size ip pp sp input pins initial target s ->
  PhaseObservation input pins (machine s).
Proof.
  intro Return. split.
  - rewrite <- checker_phases_accept. exact (proj2 (proj2 (proj2 Return))).
  - intro code. rewrite (checker_return_error _ _ _ _ _ _ _ _ _ _ _ code Return).
    split; intros [Active (e & Run & Rest)].
    + split; [exact Active|]. exists e. exact (conj (proj1 (checker_phases_error _ _ _) Run) Rest).
    + split; [exact Active|]. exists e. exact (conj (proj2 (checker_phases_error _ _ _) Run) Rest).
Qed.

End AguaLDriverPhases.
Print Assumptions AguaLDriverPhases.dispatch.
Print Assumptions AguaLDriverPhases.phase_observation.
