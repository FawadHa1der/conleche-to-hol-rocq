(** The next call is on the heap that contains all three presize
    updates. Keep the entire continuation, including all caller locals
    and the no-fuel case of the first ROM name traversal. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLProgramRun AguaLModeDispatch
  AguaLCheckModeProgram AguaLCheckLoadedCapacity AguaLCheckLoadedPins
  AguaLCheckLoadedPresize AguaLPresizeFrame AguaCheckerInlinedPart025
  AguaCheckerInlinedProgram AguaCheckerTable.
Import ListNotations X64Words AguaL AguaLProgramRun AguaLModeDispatch
  AguaLCheckModeProgram AguaLCheckLoadedCapacity AguaLCheckLoadedPins
  AguaLCheckLoadedPresize AguaLPresizeFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCheckLoadedIntern.

Definition resume p k slots tail s (r : result (list word * mem)) :=
  match r with
  | Ok (values,m) =>
      step p (exec p k) tail (setLocs (State m (locals s)) slots values)
  | Error e => Error e
  end.

Lemma call_resume p k slots name args tail s actual :
  evalArgs args s = Ok actual ->
  step p (exec p k) (Seq (Call slots name args) tail) s =
    resume p k slots tail s (run p k name actual (heap s)).
Proof.
  intro Values. cbn [step]. rewrite Values. unfold run. cbn [bind].
  unfold invoke. cbn [heap]. destruct (lookup p name) as [fd|]; [|reflexivity].
  destruct (exec p k (body fd) (State (heap s) (localsInit actual))) as [[signal t]|e];
    reflexivity.
Qed.

Definition reserveGuard :=
  Ite (Compare Ult (Len64 128) (Const (W 71))) (Stop (Const (W 0))) Skip.
Definition firstArgs := [Const (W 0); Const (W 51); Const (W 1)].
Definition afterFirst :=
  match body AguaCheckerInlinedFn0830 with Seq _ (Seq _ tail) => tail | _ => Skip end.

Lemma reserved_entry :
  body AguaCheckerInlinedFn0830 =
    Seq reserveGuard (Seq (Call [0%nat] "rom_names_to" firstArgs) afterFirst).
Proof. reflexivity. Qed.
Lemma reserved_lookup :
  lookup AguaCheckerInlinedProgram "intern_reserved_pins" = Some AguaCheckerInlinedFn0830.
Proof. reflexivity. Qed.
Lemma vector_fits :
  evalCmp Ult (binaryLength (tier0 128)) (W 71) = false.
Proof. vm_compute. reflexivity. Qed.

Local Opaque AguaCheckerInlinedProgram AguaCheckerInlinedFn0830 afterFirst
  presized loaded binaryLength checkerTable.
Lemma presized_length input pins a :
  len64 (presized input pins) a = binaryLength a.
Proof.
  rewrite <- (length_loaded input pins a).
  unfold len64. now rewrite (header_sizes (presized_frame input pins) a).
Qed.

Definition reservedEntry input pins := State (presized input pins) (localsInit []).
Lemma reserve_guard_passes p f input pins :
  step p f reserveGuard (reservedEntry input pins) = Ok (Normal,reservedEntry input pins).
Proof.
  unfold reserveGuard. cbn [step evalC evalE bind reservedEntry heap].
  now rewrite presized_length, vector_fits.
Qed.

Definition firstTraversal input pins k :=
  run AguaCheckerInlinedProgram k "rom_names_to" [W 0;W 51;W 1] (presized input pins).
Definition reservedResult input pins k :=
  bodyResult (resume AguaCheckerInlinedProgram k [0%nat] afterFirst
    (reservedEntry input pins) (firstTraversal input pins k)).

Local Opaque reserveGuard.
Theorem run_reserved input pins k :
  run AguaCheckerInlinedProgram (Datatypes.S k) "intern_reserved_pins" []
    (presized input pins) = reservedResult input pins k.
Proof.
  rewrite (@run_lookup _ _ _ _ [] _ reserved_lookup), reserved_entry, exec_unroll.
  change (bodyResult (step AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram k)
    (Seq reserveGuard (Seq (Call [0%nat] "rom_names_to" firstArgs) afterFirst))
    (reservedEntry input pins)) = reservedResult input pins k).
  cbn [step]. rewrite reserve_guard_passes. cbn [bind].
  unfold reservedResult, firstTraversal.
  exact (f_equal bodyResult (call_resume AguaCheckerInlinedProgram k [0%nat]
    "rom_names_to" firstArgs afterFirst (reservedEntry input pins) [W 0;W 51;W 1] eq_refl)).
Qed.

Definition nameContinuation input pins s k :=
  mapResult firstResult (bodyResult
    (resume AguaCheckerInlinedProgram (Datatypes.S k) [2%nat] internTail
      (internEntry input pins s) (reservedResult input pins k))).

Theorem intern_continuation input pins s k :
  internContinuation input pins s k = nameContinuation input pins s k.
Proof.
  unfold internContinuation. rewrite intern_first_call, exec_unroll.
  rewrite (call_resume AguaCheckerInlinedProgram (Datatypes.S k) [2%nat]
    "intern_reserved_pins" [] internTail (internEntry input pins s) [] eq_refl).
  rewrite (proj1 (intern_entry_fields input pins s)), run_reserved. reflexivity.
Qed.

Corollary first_traversal_error input pins s k e :
  firstTraversal input pins k = Error e ->
  internContinuation input pins s k = Error e.
Proof.
  intro Failed. rewrite intern_continuation. unfold nameContinuation, reservedResult.
  rewrite Failed. reflexivity.
Qed.

End AguaLCheckLoadedIntern.
Print Assumptions AguaLCheckLoadedIntern.run_reserved.
Print Assumptions AguaLCheckLoadedIntern.intern_continuation.
Print Assumptions AguaLCheckLoadedIntern.first_traversal_error.
