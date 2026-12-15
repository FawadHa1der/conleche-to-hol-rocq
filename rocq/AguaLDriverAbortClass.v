(** Interpret the reason and class of the staged x64 return using
    the table check for the two original calls. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLAbortSites AguaLAbortClass
  AguaCheckerSourceProgram AguaLStatementContract AguaLDriverSource
  AguaLDriverErrorObservation AguaLDriverPhases AguaLNumericChecker.
Import X64Words X64 AguaLAbortSites AguaLAbortClass AguaLStatementContract
  AguaLDriverSource AguaLDriverErrorObservation AguaLDriverPhases AguaLNumericChecker.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDriverAbortClass.

Lemma same_class code : classBits code = checker_error_tag code.
Proof. reflexivity. Qed.

Lemma dispatch_safe (first : AguaL.result (list word * AguaL.mem))
    (second : word -> AguaL.mem -> AguaL.result (list word * AguaL.mem)) :
  Allowed consistent first -> (forall n m, Allowed consistent (second n m)) ->
  Allowed consistent (DriverResult first second).
Proof.
  intros A B. destruct first as [[vs m]|e]; [|exact A].
  cbn [DriverResult]. destruct (Z.ltb (U (hd (W 0) vs)) halfModulus);
    [exact I|apply B].
Qed.

Local Opaque AguaCheckerSourceProgram AguaL.run.
Lemma phases_safe input pins : Allowed consistent (phases input pins).
Proof.
  unfold phases. apply dispatch_safe.
  - unfold phaseA. apply checker_safe.
  - intros n m. unfold phaseB. apply checker_safe.
Qed.

Local Opaque phases checker_error_tag.
Definition ErrorReport input pins code :=
  Listed code /\
  (checker_error_tag code <> W 0 ->
    (checker_error_tag code = W 1 \/ checker_error_tag code = W 2) /\
    phases input pins = AguaL.Error (AguaL.Aborted code)).

Lemma report input pins e code :
  phases input pins = AguaL.Error e -> errorCode e = code ->
  ErrorReport input pins code.
Proof.
  intros Run Value.
  pose proof (failure_listed _ _ e (phases_safe input pins) Run) as Table.
  rewrite Value in Table. split; [exact Table|]. intro Nonzero. split.
  - destruct Table as [Options _]. rewrite !same_class in Options.
    destruct Options as [Zero|Tagged]; [contradiction|exact Tagged].
  - rewrite (nonzero_tag_abort _ _ Value Nonzero) in Run. exact Run.
Qed.

Lemma observe input pins d :
  PhaseObservation input pins d -> regs d RDX = W 2 ->
  ErrorReport input pins (regs d RAX).
Proof.
  intros [_ Failure] Status.
  destruct (proj1 (Failure (regs d RAX)) (conj Status eq_refl))
    as [_ (e & Run & _ & Value)].
  exact (report input pins e _ Run Value).
Qed.

Theorem return_report bias base size ip pp sp input pins original target s :
  CheckerReturn bias base size ip pp sp input pins original target s ->
  regs (machine s) RDX = W 2 -> ErrorReport input pins (regs (machine s) RAX).
Proof.
  intro Return. exact (observe input pins _ (phase_observation _ _ _ _ _ _ _ _ _ _ _ Return)).
Qed.

End AguaLDriverAbortClass.
Print Assumptions AguaLDriverAbortClass.return_report.
