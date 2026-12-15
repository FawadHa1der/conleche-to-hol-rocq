(** Read the low two class bits and the remaining reason bits as
    main.c print_verdict does on an error return. Prove both fields
    are consistent with the pinned reason table. This does not yet
    identify the ConRon error that justifies a rejection or decline. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64CompilerBin AguaL AguaLAbortSites
  AguaLCheckerVerdictData AguaCheckerSourceProgram AguaLStatementContract
  AguaLDriverSource AguaLDriverErrorObservation AguaLDriverPhases AguaLNumericChecker.
Import X64Words X64 X64CompilerBin AguaLAbortSites AguaLStatementContract
  AguaLDriverSource AguaLDriverErrorObservation AguaLDriverPhases AguaLNumericChecker.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDriverAbortClass.

Definition reason code := Z.to_nat (U (evalBin BShr code (W 2))).
Definition consistent code :=
  let tag := checker_error_tag code in
  (X64Words.eqb tag (W 0) || X64Words.eqb tag (W 1) || X64Words.eqb tag (W 2)) &&
  match nth_error reasonTags (reason code) with
  | None => false
  | Some t => X64Words.eqb tag (W t)
  end.
Definition Listed code :=
  (checker_error_tag code = W 0 \/ checker_error_tag code = W 1 \/
   checker_error_tag code = W 2) /\
  exists t, nth_error reasonTags (reason code) = Some t /\ checker_error_tag code = W t.

Lemma listed code : consistent code = true -> Listed code.
Proof.
  unfold consistent. intros Check. apply andb_true_iff in Check as [Class Entry]. split.
  - rewrite !orb_true_iff, !X64Words.eqb_spec in Class. tauto.
  - revert Entry. destruct (nth_error reasonTags (reason code)) as [t|]; [|discriminate].
    intro Entry. exists t. split; [reflexivity|exact (proj1 (X64Words.eqb_spec _ _) Entry)].
Qed.

Definition every (_ : string) := true.
Lemma program_tags : Closed consistent every AguaCheckerSourceProgram.
Proof. apply all_bodies. vm_compute; reflexivity. Qed.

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
Lemma checker_safe fuel f vs m :
  Allowed consistent (AguaL.run AguaCheckerSourceProgram fuel f vs m).
Proof.
  exact (run_result consistent every AguaCheckerSourceProgram fuel f vs m program_tags eq_refl).
Qed.

Lemma phases_safe input pins : Allowed consistent (phases input pins).
Proof.
  unfold phases. apply dispatch_safe.
  - unfold phaseA. apply checker_safe.
  - intros n m. unfold phaseB. apply checker_safe.
Qed.

Lemma zero_consistent : consistent (W 0) = true.
Proof. vm_compute; reflexivity. Qed.

Lemma failure_listed A (r : AguaL.result A) e :
  Allowed consistent r -> r = AguaL.Error e -> Listed (errorCode e).
Proof.
  intros Safe Run. rewrite Run in Safe. apply listed.
  destruct e; [exact zero_consistent|exact zero_consistent|exact zero_consistent|exact Safe].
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
  - destruct Table as [[Zero|Tagged] _]; [contradiction|exact Tagged].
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
