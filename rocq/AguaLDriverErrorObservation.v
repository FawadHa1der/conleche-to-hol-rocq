(** The error path of the scalar checker driver. The second run is
    reached only after a marked first result, with exactly that heap
    and the unmarked range. This identifies the L error and its word.
    Interpreting the low two bits in the higher-level checker is separate. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64CompilerBin AguaL
  AguaLStatementContract AguaLDriverSource AguaLDriverSuccess
  AguaCheckerCompleteDriverExecution AguaLDriverObservation AguaLNumericChecker.
Import X64Words X64 X64CompilerBin AguaLStatementContract AguaLDriverSource
  AguaLDriverSuccess AguaLDriverObservation AguaLNumericChecker.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDriverErrorObservation.
Local Opaque checkerDriverFirst checkerDriverSecond.

Definition CheckerDriverSourceError input pins e :=
  checkerDriverFirst input pins = AguaL.Error e \/
  exists vs m, checkerDriverFirst input pins = AguaL.Ok (vs,m) /\
    halfModulus <= U (hd (W 0) vs) /\
    checkerDriverSecond (sub (hd (W 0) vs) (W halfModulus)) m = AguaL.Error e.

Theorem source_error_result input pins e :
  CheckerDriverSourceError input pins e <->
  checkerDriverResult input pins = AguaL.Error e.
Proof.
  split.
  - unfold checkerDriverResult. intros [First|(vs & m & First & Marked & Second)].
    + rewrite First. reflexivity.
    + rewrite First. cbn [DriverResult].
      rewrite (proj2 (Z.ltb_ge _ _) Marked). exact Second.
  - intro Run. unfold checkerDriverResult in Run.
    destruct (checkerDriverFirst input pins) as [[vs m]|err] eqn:First;
      cbn [DriverResult] in Run.
    + destruct (Z.ltb (U (hd (W 0) vs)) halfModulus) eqn:Direct; [discriminate|].
      right. exists vs,m. split; [exact First|].
      split; [exact (proj1 (Z.ltb_ge _ _) Direct)|exact Run].
    + left. exact (eq_trans First Run).
Qed.

Local Lemma error_not_decline : W 2 <> W 1.
Proof. intro E. apply (f_equal U) in E. vm_compute in E. discriminate. Qed.

Lemma source_reply_error r d code :
  SourceReply r d ->
  ((regs d RDX = W 2 /\ regs d RAX = code) <->
   (regs d RDX <> W 1 /\ exists e, r = AguaL.Error e /\
     e <> AguaL.OutOfFuel /\ errorCode e = code)).
Proof.
  intro Reply. split.
  - intros [Status Word].
    assert (Active : regs d RDX <> W 1) by (rewrite Status; exact error_not_decline).
    split; [exact Active|].
    destruct Reply as [Decline|[[Success _]|[_ (e & Run & Live & Value)]]].
    + contradiction.
    + exfalso. exact ((proj2 driver_status_distinct) (eq_trans (eq_sym Success) Status)).
    + exists e. split; [exact Run|]. split; [exact Live|].
      exact (eq_trans (eq_sym Value) Word).
  - intros [Active (e & Run & Live & Word)].
    destruct Reply as [Decline|[[_ (vs & m & Ok & _)]|[Status (f & Error & _ & Value)]]].
    + contradiction.
    + rewrite Run in Ok. discriminate.
    + rewrite Run in Error. injection Error as Same. subst f.
      split; [exact Status|exact (eq_trans Value Word)].
Qed.

Theorem checker_return_error bias base size ip pp sp input pins original target s code :
  CheckerReturn bias base size ip pp sp input pins original target s ->
  ((regs (machine s) RDX = W 2 /\ regs (machine s) RAX = code) <->
   (regs (machine s) RDX <> W 1 /\ exists e, CheckerDriverSourceError input pins e /\
     e <> AguaL.OutOfFuel /\ errorCode e = code)).
Proof.
  intros [_ [_ [Reply _]]].
  pose proof (source_reply_error _ _ code Reply) as Observation.
  split.
  - intro Report. destruct (proj1 Observation Report) as [Active (e & Failure & Rest)].
    split; [exact Active|]. exists e. split; [|exact Rest].
    exact (proj2 (source_error_result input pins e) Failure).
  - intros [Active (e & Failure & Rest)]. apply (proj2 Observation).
    split; [exact Active|]. exists e. split; [|exact Rest].
    exact (proj1 (source_error_result input pins e) Failure).
Qed.

Definition checker_error_tag code := evalBin BAnd code (W 3).
Local Lemma tag_zero : checker_error_tag (W 0) = W 0.
Proof. vm_compute. reflexivity. Qed.

Lemma nonzero_tag_abort e code :
  errorCode e = code -> checker_error_tag code <> W 0 -> e = AguaL.Aborted code.
Proof.
  intro Value. subst code. destruct e; intro Tag; try reflexivity;
    exfalso; apply Tag; exact tag_zero.
Qed.

Corollary checker_return_abort bias base size ip pp sp input pins original target s :
  CheckerReturn bias base size ip pp sp input pins original target s ->
  regs (machine s) RDX = W 2 ->
  checker_error_tag (regs (machine s) RAX) <> W 0 ->
  let failure := AguaL.Aborted (regs (machine s) RAX) in
  checkerDriverResult input pins = AguaL.Error failure /\
  CheckerDriverSourceError input pins failure.
Proof.
  intros Return Status Tag.
  destruct (proj1 (checker_return_error bias base size ip pp sp input pins original target s
    (regs (machine s) RAX) Return) (conj Status eq_refl)) as [_ (e & Phase & _ & Value)].
  pose proof (nonzero_tag_abort _ _ Value Tag) as Abort. subst e.
  split; [exact (proj1 (source_error_result _ _ _) Phase)|exact Phase].
Qed.

End AguaLDriverErrorObservation.
Print Assumptions AguaLDriverErrorObservation.source_error_result.
Print Assumptions AguaLDriverErrorObservation.checker_return_error.
Print Assumptions AguaLDriverErrorObservation.checker_return_abort.
