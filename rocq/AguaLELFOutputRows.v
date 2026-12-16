(** Attach the prepared source accesses to the same execution that
    requested an output line. This includes a later failure in phase B,
    even if the reported class is zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ELFMapping X64ELFMainCall X64OutputBytes
  AguaL AguaLDriverSource AguaLDriverPhases AguaLNumericChecker AguaLCheckerImage
  AguaLPendingDriver AguaLELFPending AguaLELFChecker AguaLELFMainCall
  AguaLELFInstallation AguaLELFInstallBranch AguaLELFSourceRows AguaLELFWholeImage
  AguaLELFOutput AguaLSourceOutput AguaLELFSourceOutput.
Import ListNotations X64Words X64 X64ELFMapping X64ELFMainCall X64OutputBytes
  AguaLDriverSource AguaLDriverPhases AguaLNumericChecker AguaLCheckerImage
  AguaLPendingDriver AguaLELFPending AguaLELFChecker AguaLELFMainCall
  AguaLELFInstallation AguaLELFInstallBranch AguaLELFWholeImage
  AguaLELFOutput AguaLSourceOutput AguaLELFSourceOutput.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import X64CallerExecution AguaLELFPrintRequest.
Module AguaLELFOutputRows.

Local Opaque heapBase heapSize inputBase stackPointer checkerText filePins pinPointer
  W U phaseA phaseB.

Definition FailedAt input pins e :=
  phaseA input pins = AguaL.Error e \/
  exists m count, Handoff input pins m count /\ InstalledReads input m count /\
    phaseB count m = AguaL.Error e.

Lemma failed_at input pins e :
  Z.of_nat (List.length input) < halfModulus ->
  phases input pins = AguaL.Error e ->
  FailedAt input pins e.
Proof.
  intros Small Run. destruct (phaseA input pins) as [[vs m]|err] eqn:First.
  - destruct (classified _ _ _ _ First) as [Rejected|[Installed (n & Count & Values)]].
    + subst vs. unfold phases in Run. rewrite First in Run.
      cbn [DriverResult hd] in Run. rewrite one_low in Run. discriminate Run.
    + subst vs. assert (Hand : Handoff input pins m n)
        by exact (conj First (conj Installed Count)).
      right. exists m,n. split; [exact Hand|]. split.
      * exact (installed_reads _ _ _ (handoff_prepared _ _ _ _ Small Hand)).
      * rewrite (forwarded _ _ _ _ Hand) in Run. exact Run.
  - left. unfold phases in Run. rewrite First in Run. exact (eq_trans First Run).
Qed.

Lemma malformed_no_rows input m count :
  AguaLELFSourceRows.Malformed input -> InstalledReads input m count -> False.
Proof.
  intros (chunks & reason & Bytes & Bad)
    (user & levels & start & raw & k & sig & last & [_ [_ Parse]] & _).
  rewrite (Parse chunks Bytes) in Bad. discriminate Bad.
Qed.

Definition RowReport input pins final out l :=
  (AcceptRequest out <-> regs (machine final) RDX <> W 1 /\
     AcceptedRun input pins (machine final)) /\
  (forall e, l = Failure e -> FailedAt input pins e) /\
  (AguaLELFSourceRows.Malformed input ->
    ~ AcceptRequest out /\
    (l = Exhausted \/ l = Plain (W 1) \/
     exists e, l = Failure e /\ phaseA input pins = AguaL.Error e)).

Lemma row_report input pins initial final branch out l :
  Z.of_nat (List.length input) < halfModulus ->
  AguaLELFPrintRequest.SourceResult input pins initial final branch out l ->
  RowReport input pins final out l.
Proof.
  intros Small [Return [Result [Request _]]].
  assert (Accepted : AcceptRequest out <->
      regs (machine final) RDX <> W 1 /\ AcceptedRun input pins (machine final)).
  { split.
    - intro Pointer.
      pose proof (proj2 (register_accept _ _ _ _ _ _ _ _ _ _ _ Return)
        (proj1 Request Pointer)) as Registers.
      pose proof (verdict _ _ _ _ _ _ _ _ _ _ _ Return) as Report.
      destruct (proj1 (exact_result _ _ _ _ _ _ Small Report) Registers)
        as [Live (m & n & last & Hand & Prepared & Pending & Rest)].
      split; [exact Live|]. exists m,n,last.
      exact (conj Hand (conj (installed_reads _ _ _ Prepared) (conj Pending Rest))).
    - intros [Live (m & n & last & Hand & _ & Pending & _)].
      apply (proj2 Request). split; [exact Live|].
      exists m,n,last. exact (conj Hand Pending). }
  assert (FailureSite : forall e, l = Failure e -> FailedAt input pins e).
  { intros e Eq. subst l. exact (failed_at _ _ _ Small (proj1 (proj1 (proj2 Result)))). }
  split; [exact Accepted|]. split; [exact FailureSite|]. intro Bad.
  assert (NoAccept : ~ AcceptRequest out).
  { intro Pointer. destruct (proj1 Accepted Pointer) as [_ (m & n & last & _ & Rows & _)].
    exact (malformed_no_rows _ _ _ Bad Rows). }
  split; [exact NoAccept|].
  destruct l as [| |v|e].
  - left. reflexivity.
  - exfalso. apply NoAccept.
    exact (proj2 (accept_pointer _ _ _ (proj2 (proj2 (proj2 Result)))) eq_refl).
  - right. left. exact (f_equal Plain (proj1 (proj1 (proj2 Result)))).
  - right. right. exists e. split; [reflexivity|].
    destruct (FailureSite e eq_refl) as [First|(m & n & _ & Rows & _)].
    + exact First.
    + exact (False_rect _ (malformed_no_rows _ _ _ Bad Rows)).
Qed.

Theorem whole_output_rows image value input save d :
  GuardFile image checkerText -> FileAt image 1495731 outputText ->
  Z.of_nat (List.length input) <= 64110976827376 ->
  (List.length save = 48)%nat ->
  Execution image value input save d
    (fun _ final _ out l => RowReport input (filePins image) final out l).
Proof.
  intros FileOK Slice Space Saved.
  assert (Small : Z.of_nat (List.length input) < halfModulus)
    by (unfold halfModulus; lia).
  refine (AguaLELFSourceOutput.extend image value input save d _
    (whole_output image value input save d FileOK Slice Space Saved) _).
  intros initial final branch out l (Return & Result & Request & Gate & _).
  apply (row_report input (filePins image) initial final branch out l Small).
  exact (conj Return (conj Result (conj Request Gate))).
Qed.

(** Retain the same elaborated source and requested line across the
    complete path from the job-count test through the indirect jump. *)
Theorem caller_rows image value input mode rs d :
  AguaLELFPrintRequest.Image image ->
  Z.of_nat (List.length input) <= 64110976827376 ->
  X64CallerExecution.jobs mode < 2 ->
  AguaLELFPrintRequest.Run image value input mode rs d
    (fun _ final _ out l => RowReport input (filePins image) final out l).
Proof.
  intros FileOK Space Few.
  assert (Small : Z.of_nat (List.length input) < halfModulus)
    by (unfold halfModulus; lia).
  refine (AguaLELFPrintRequest.request image value input mode rs d _ FileOK Space Few _).
  intros initial final branch out l Seen.
  exact (row_report input (filePins image) initial final branch out l Small Seen).
Qed.

End AguaLELFOutputRows.
Print Assumptions AguaLELFOutputRows.whole_output_rows AguaLELFOutputRows.caller_rows.
