(** Exit status of print_verdict in ConAgua main.c (lines 79-95).
    This models the C decision on the two result words. It neither
    executes the C code nor assumes the checker agrees with ConRon. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLStatementContract
  AguaCheckerDriverAcceptance AguaLDriverSuccess AguaLDriverErrorObservation
  AguaLDriverPhases AguaLDriverPhaseHeap AguaLPendingDriver AguaLELFPending
  AguaLAbortClass AguaLDriverAbortClass AguaLPendingFailure.
Import X64Words X64 AguaLStatementContract AguaLDriverSuccess AguaLDriverErrorObservation
  AguaLDriverPhases AguaLDriverPhaseHeap AguaLPendingDriver AguaLELFPending
  AguaLAbortClass AguaLDriverAbortClass AguaLPendingFailure.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLProcessStatus.

Definition abortStatus tag : Z :=
  if X64Words.eqb tag (W 1) then 1 else
  if X64Words.eqb tag (W 2) then 2 else 3.

Definition exitCode d : Z :=
  if X64Words.eqb (regs d RDX) (W 0) then
    if X64Words.eqb (regs d RAX) checkerAccept then 0 else 3
  else if X64Words.eqb (regs d RDX) (W 1) then 3
  else abortStatus (checker_error_tag (regs d RAX)).

Local Lemma two_not_one : W 2 <> W 1.
Proof. intro Same. apply (f_equal U) in Same. vm_compute in Same. discriminate. Qed.

Local Opaque checkerAccept checker_error_tag W U phaseA phases.
Lemma exit_ok d : regs d RDX = W 0 ->
  exitCode d = (if X64Words.eqb (regs d RAX) checkerAccept then 0 else 3).
Proof. intro Status. unfold exitCode. rewrite Status, X64Words.eqb_refl. reflexivity. Qed.

Lemma exit_resource d : regs d RDX = W 1 -> exitCode d = 3.
Proof.
  intro Status. unfold exitCode. rewrite Status, X64Words.eqb_refl.
  rewrite (proj2 (X64Words.eqb_false _ _) (not_eq_sym (proj1 driver_status_distinct))).
  reflexivity.
Qed.

Lemma exit_abort d : regs d RDX = W 2 ->
  exitCode d = abortStatus (checker_error_tag (regs d RAX)).
Proof.
  intro Status. unfold exitCode. rewrite Status.
  rewrite (proj2 (X64Words.eqb_false _ _) (not_eq_sym (proj2 driver_status_distinct))).
  rewrite (proj2 (X64Words.eqb_false _ _) two_not_one). reflexivity.
Qed.

Lemma abort_zero : abortStatus (W 0) = 3.
Proof.
  unfold abortStatus.
  rewrite (proj2 (X64Words.eqb_false _ _) (proj1 driver_status_distinct)).
  rewrite (proj2 (X64Words.eqb_false _ _) (proj2 driver_status_distinct)). reflexivity.
Qed.

Lemma abort_one : abortStatus (W 1) = 1.
Proof. unfold abortStatus. rewrite X64Words.eqb_refl. reflexivity. Qed.

Lemma abort_two : abortStatus (W 2) = 2.
Proof.
  unfold abortStatus. rewrite (proj2 (X64Words.eqb_false _ _) two_not_one).
  rewrite X64Words.eqb_refl. reflexivity.
Qed.

Definition Origin input pins code :=
  phaseA input pins = AguaL.Error (AguaL.Aborted code) \/
  FailingItem input pins code.

(** The failing item includes the failed check_pending_go invocation.
    It therefore suffices in reverse, even without the rest of the
    information about the successful prefix of the loop. *)
Lemma origin_path input pins code : Origin input pins code -> Path input pins code.
Proof.
  intros [First|(m & n & fuel & header & i & k & start & Hand & Fuel & Read & Call & _)].
  - left. exact First.
  - right. exists m,n. split; [exact Hand|].
    exists fuel,header. exact (conj Fuel (conj Read Call)).
Qed.

Definition Cause input pins d t :=
  regs d RDX <> W 1 /\
  exists code, checker_error_tag code = W t /\ Origin input pins code.

(** Recover the original abort code, not just its class, on every
    non-resource return. This direction does not assume RDX = 2. *)
Lemma recover input pins d code :
  PhaseObservation input pins d -> regs d RDX <> W 1 ->
  Origin input pins code -> regs d RDX = W 2 /\ regs d RAX = code.
Proof.
  intros [_ Failure] Live Source. apply (proj2 (Failure code)).
  split; [exact Live|]. exists (AguaL.Aborted code).
  split; [exact (proj2 (abort_iff _ _ _) (origin_path _ _ _ Source))|].
  split; [discriminate|reflexivity].
Qed.

Lemma tagged_status input pins d :
  PhaseObservation input pins d -> regs d RDX = W 2 ->
  (exitCode d = 3 /\ checker_error_tag (regs d RAX) = W 0) \/
  (exitCode d = 1 /\ checker_error_tag (regs d RAX) = W 1 /\ Tagged input pins (regs d RAX)) \/
  (exitCode d = 2 /\ checker_error_tag (regs d RAX) = W 2 /\ Tagged input pins (regs d RAX)).
Proof.
  intros Phase Status.
  pose proof (observe input pins d Phase Status) as Report.
  destruct (proj1 (proj1 Report)) as [Zero|[One|Two]].
  - rewrite same_class in Zero. left. split; [|exact Zero].
    rewrite (exit_abort _ Status), Zero. exact abort_zero.
  - rewrite same_class in One. right. left. split.
    + rewrite (exit_abort _ Status), One. exact abort_one.
    + split; [exact One|]. apply (locate _ _ _ Report). rewrite One.
      exact (not_eq_sym (proj1 driver_status_distinct)).
  - rewrite same_class in Two. right. right. split.
    + rewrite (exit_abort _ Status), Two. exact abort_two.
    + split; [exact Two|]. apply (locate _ _ _ Report). rewrite Two.
      exact (not_eq_sym (proj2 driver_status_distinct)).
Qed.

Definition Other input pins d :=
  regs d RDX = W 1 \/
  (regs d RDX = W 0 /\ regs d RAX = W 1 /\
    exists m, phaseA input pins = AguaL.Ok (cons (W 1) nil,m)) \/
  (regs d RDX = W 2 /\ checker_error_tag (regs d RAX) = W 0).

Definition Exact input pins d :=
  (exitCode d = 0 <-> regs d RDX <> W 1 /\ CompletedPending input pins) /\
  (exitCode d = 1 <-> Cause input pins d 1) /\
  (exitCode d = 2 <-> Cause input pins d 2) /\
  (exitCode d = 3 <-> Other input pins d).

Lemma other_status input pins d : Other input pins d -> exitCode d = 3.
Proof.
  intros [Resource|[[Status [Word _]]|[Status Zero]]].
  - exact (exit_resource _ Resource).
  - rewrite (exit_ok _ Status), Word.
    rewrite (proj2 (X64Words.eqb_false _ _) reject_distinct). reflexivity.
  - rewrite (exit_abort _ Status), Zero. exact abort_zero.
Qed.

Lemma cause_status input pins d t :
  PhaseObservation input pins d -> Cause input pins d t ->
  exitCode d = abortStatus (W t).
Proof.
  intros Phase [Live (code & Tag & Source)].
  destruct (recover _ _ _ _ Phase Live Source) as [Status Word].
  rewrite (exit_abort _ Status), Word, Tag. reflexivity.
Qed.

Lemma alternatives base ip pp input pins d :
  PhaseObservation input pins d -> Reply base ip pp input pins d ->
  Verdict base ip pp input pins d ->
  (exitCode d = 0 /\ regs d RDX = W 0 /\ regs d RAX = checkerAccept) \/
  (exitCode d = 1 /\ Cause input pins d 1) \/
  (exitCode d = 2 /\ Cause input pins d 2) \/
  (exitCode d = 3 /\ Other input pins d).
Proof.
  intros Phase Heap [_ Result].
  destruct Heap as [Resource|[[Status _]|[Status _]]].
  - right. right. right. split; [exact (exit_resource _ Resource)|].
    left. exact Resource.
  - destruct (Result Status) as [[Word (m & First & _)]|[Word _]].
    + right. right. right.
      assert (Source : Other input pins d).
      { right. left. split; [exact Status|]. split; [exact Word|]. exists m. exact First. }
      exact (conj (other_status _ _ _ Source) Source).
    + left. split; [|exact (conj Status Word)].
      rewrite (exit_ok _ Status), Word, X64Words.eqb_refl. reflexivity.
  - assert (Live : regs d RDX <> W 1) by (rewrite Status; exact two_not_one).
    destruct (tagged_status _ _ _ Phase Status)
      as [[Exit Zero]|[[Exit [One [_ [_ Source]]]]|[Exit [Two [_ [_ Source]]]]]].
    + right. right. right. split; [exact Exit|]. right. right. exact (conj Status Zero).
    + right. left. split; [exact Exit|]. split; [exact Live|].
      exists (regs d RAX). exact (conj One Source).
    + right. right. left. split; [exact Exit|]. split; [exact Live|].
      exists (regs d RAX). exact (conj Two Source).
Qed.

(** The alternative answers are distinguished by the integer status
    alone. Eliminate the four-way disjunction before specializing the
    answer predicates to the large concrete interpreter terms. *)
Local Lemma select_status (z : Z) (P Q R S : Prop) :
  (z = 0 /\ P) \/ (z = 1 /\ Q) \/ (z = 2 /\ R) \/ (z = 3 /\ S) ->
  (z = 0 -> P) /\ (z = 1 -> Q) /\ (z = 2 -> R) /\ (z = 3 -> S).
Proof.
  intros [[-> A]|[[-> A]|[[-> A]|[-> A]]]];
    repeat split; intro Eq; first [discriminate Eq|exact A].
Qed.

Theorem exact_status base ip pp input pins d :
  PhaseObservation input pins d -> Reply base ip pp input pins d ->
  Verdict base ip pp input pins d -> Exact input pins d.
Proof.
  intros Phase Heap Result.
  destruct (select_status _ _ _ _ _ (alternatives _ _ _ _ _ _ Phase Heap Result))
    as [Accepted [Rejected [Declined OtherExit]]].
  unfold Exact. split.
  - rewrite <- (proj1 Result). split; [exact Accepted|].
    intros [Status Word]. rewrite (exit_ok _ Status), Word, X64Words.eqb_refl. reflexivity.
  - split.
    + split; [exact Rejected|]. intro C. rewrite (cause_status _ _ _ _ Phase C). exact abort_one.
    + split.
      * split; [exact Declined|]. intro C. rewrite (cause_status _ _ _ _ Phase C). exact abort_two.
      * split; [exact OtherExit|exact (other_status input pins d)].
Qed.

End AguaLProcessStatus.
Print Assumptions AguaLProcessStatus.exact_status.
Print Assumptions AguaLProcessStatus.recover.
