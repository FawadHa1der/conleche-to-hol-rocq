(** Give the source CLI one file, matching the short argument of the
    boot witness. The source output contains a count and a mode. The
    machine line has its own, different representation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall Frontend SourceCliArgs SourceCliRun
  SourceCliReport SourceAcceptedOutput SourceParallelPool SourceScheduledFrontend
  SourceDriverReport AguaLFrontAllFileFast AguaLELFSourceReport AguaLELFReportCases.
Import ListNotations AguaLFrontAllFileFast.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLELFSourceCli.
Module A := SourceCliArgs.
Module R := SourceCliReport.
Definition file : A.Text := [97].
Definition jobs hardware := if Nat.eqb hardware 0 then 1 else hardware.

Lemma dispatch hardware :
  A.dispatch [file] hardware = A.Check file ModeVerified 0 (jobs hardware) false.
Proof. reflexivity. Qed.

Definition Output hardware user result :=
  R.Checked file ModeVerified 0 (jobs hardware) false
    (SourceDriverReport.Checked (List.length (Frontend.st_decls user)) result).

Definition Accepted input user reserved env :=
  forall hardware (inputs : A.Text -> list Frontend.ByteArray) missing hash,
    Frontend.concatBytes (inputs file) = octets input ->
    let out := Output hardware user (inr env) in
    R.run [file] hardware reserved inputs missing hash = Some out /\
    SourceCliRun.run [file] hardware reserved inputs missing hash =
      Some (SourceCliRun.Checked file ModeVerified 0 (jobs hardware) false (inr env)) /\
    R.acceptedStdout out =
      Some (SourceAcceptedOutput.line ModeVerified (List.length (Frontend.st_decls user))).

Definition Rejected input user reserved error :=
  forall hardware (inputs : A.Text -> list Frontend.ByteArray) missing hash,
    Frontend.concatBytes (inputs file) = octets input ->
    let why := SourceParallelPool.CheckFailure error in
    let out := Output hardware user (inl why) in
    R.run [file] hardware reserved inputs missing hash = Some out /\
    SourceCliRun.run [file] hardware reserved inputs missing hash =
      Some (SourceCliRun.Checked file ModeVerified 0 (jobs hardware) false
        (inl (SourceScheduledFrontend.ParallelFailure why))) /\
    R.acceptedStdout out = None.

Theorem accepted input user reserved env :
  AguaLELFSourceReport.Reports input user ModeVerified reserved env ->
  Accepted input user reserved env.
Proof.
  intros Reports hardware inputs missing hash Bytes out.
  pose proof (proj1 (proj2 (Reports _ Bytes) missing hash (jobs hardware))) as Checked.
  assert (Run : R.run [file] hardware reserved inputs missing hash = Some out).
  { unfold R.run. rewrite dispatch, Checked. reflexivity. }
  split; [exact Run|]. split; [|reflexivity].
  rewrite <- R.erasure, Run. reflexivity.
Qed.

Theorem rejected input user reserved error :
  AguaLELFReportCases.Errors input user ModeVerified reserved error ->
  Rejected input user reserved error.
Proof.
  intros Reports hardware inputs missing hash Bytes why out.
  pose proof (proj1 (proj2 (Reports _ Bytes) missing hash (jobs hardware))) as Checked.
  assert (Run : R.run [file] hardware reserved inputs missing hash = Some out).
  { unfold R.run. rewrite dispatch, Checked. reflexivity. }
  split; [exact Run|]. split; [|reflexivity].
  rewrite <- R.erasure, Run. reflexivity.
Qed.

Lemma exclusive input user reserved env error :
  Accepted input user reserved env -> Rejected input user reserved error -> False.
Proof.
  intros Ayes Ano.
  set (inputs := fun _ : A.Text => [octets input]).
  assert (Bytes : Frontend.concatBytes (inputs file) = octets input).
  { cbn [inputs Frontend.concatBytes]. apply app_nil_r. }
  set (missing := BlockInstallation.mkBlockError BlockInstallation.Internal
    BlockInstallation.MissingContainer).
  pose proof (proj1 (Ayes 0 inputs missing (fun _ => 0) Bytes)) as Good.
  pose proof (proj1 (Ano 0 inputs missing (fun _ => 0) Bytes)) as Bad.
  rewrite Good in Bad. discriminate Bad.
Qed.
End AguaLELFSourceCli.
Print Assumptions AguaLELFSourceCli.dispatch AguaLELFSourceCli.accepted
  AguaLELFSourceCli.rejected AguaLELFSourceCli.exclusive.
