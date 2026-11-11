(** Exhaustion, source failure and coded abort preserve arbitrary external
    memory predicates while executing their exact status and RET paths. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare
  AguaL AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLStatementContract AguaLPhysicalLayout
  AguaLTrampolineStatus AguaLTrampolineStatusLayout AguaLTrampolineCaller AguaLTrampolineFinish
  AguaLTrampolineExit AguaLCompilerOutcome AguaLTrampolineErrorPaths AguaLTrampolineExitFrame.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLStatementContract AguaLPhysicalLayout
  AguaLTrampolineStatus AguaLTrampolineStatusLayout AguaLTrampolineCaller AguaLTrampolineFinish
  AguaLTrampolineExit AguaLCompilerOutcome AguaLTrampolineErrorPaths AguaLTrampolineExitFrame.
Open Scope string_scope.
Set Implicit Arguments.
Module AguaLTrampolineErrorFrame.
Theorem exhausted_run_frame prog (h:Host prog) G entry np site sp original target r d (Q:memory->Prop) :
  np=entryArguments G -> (24<=sp)%nat -> StatusLayout h entry site ->
  Segment prog (site+11) (finishCode (layoutTable G) np) -> CallerSaved G sp original target d -> Q (dmem d) ->
  Eventually (hostExecutable h) (ReturnedWith G sp original target r Q) (State d (labels (hostExecutable h) "ca_exhausted")).
Proof.
  intros Count Space Layout Finish Saved Predicate; rewrite (status_exhausted_label Layout).
  eapply (@status_jump_correct 1 d prog h (site+3) d); [exact (status_exhausted Layout)|reflexivity|].
  intros u ->; rewrite (status_finish_label Layout); eapply finish_run_frame;
    [exact Count|exact Space| |apply exhausted_outcome|exact Finish|exact Predicate].
  eapply caller_saved_frame with (d:=d); [reflexivity|reflexivity|exact Saved].
Qed.
Theorem abort_result_run_frame prog (h:Host prog) G entry np site sp original target r d (Q:memory->Prop) :
  np=entryArguments G -> (24<=sp)%nat -> StatusLayout h entry site ->
  Segment prog (site+11) (finishCode (layoutTable G) np) -> CallerSaved G sp original target d ->
  OutcomeRel G r (abortState d) -> Q (dmem d) ->
  Eventually (hostExecutable h) (ReturnedWith G sp original target r Q) (State d (labels (hostExecutable h) "ca_abort")).
Proof.
  intros Count Space Layout Finish Saved Outcome Predicate; rewrite (status_abort_label Layout).
  eapply (@abort_status_correct d prog h (site+8) d); [exact (status_abort Layout)|reflexivity|].
  intros u ->; change (Eventually (hostExecutable h) (ReturnedWith G sp original target r Q) (State (abortState d) (addrOf h (site+8+2)))).
  replace (site+8+2)%nat with (site+10)%nat by lia; rewrite (status_finish_fallthrough Layout).
  eapply finish_run_frame; [exact Count|exact Space| |right; exact Outcome|exact Finish|exact Predicate].
  eapply caller_saved_frame with (d:=d); [reflexivity|reflexivity|exact Saved].
Qed.
Theorem aborted_run_frame prog (h:Host prog) G entry np site sp original target value d (Q:memory->Prop) :
  np=entryArguments G -> (24<=sp)%nat -> StatusLayout h entry site ->
  Segment prog (site+11) (finishCode (layoutTable G) np) -> CallerSaved G sp original target d ->
  regs d RBX=value -> Q (dmem d) ->
  Eventually (hostExecutable h) (ReturnedWith G sp original target (AguaL.Error (AguaL.Aborted value)) Q)
    (State d (labels (hostExecutable h) "ca_abort")).
Proof. intros; eapply abort_result_run_frame; eauto using aborted_outcome. Qed.
Theorem plain_error_run_frame prog (h:Host prog) G entry np site sp original target e d (Q:memory->Prop) :
  np=entryArguments G -> (24<=sp)%nat -> StatusLayout h entry site ->
  Segment prog (site+11) (finishCode (layoutTable G) np) -> CallerSaved G sp original target d ->
  PlainError e -> Q (dmem d) ->
  Eventually (hostExecutable h) (ReturnedWith G sp original target (AguaL.Error e) Q)
    (State d (labels (hostExecutable h) "ca_error")).
Proof.
  intros Count Space Layout Finish Saved Plain Predicate; rewrite (status_error_label Layout).
  eapply (@error_prefix_correct d prog h (site+6) d); [exact (status_error_prefix Layout)|reflexivity|].
  intros u ->; change (Eventually (hostExecutable h) (ReturnedWith G sp original target (AguaL.Error e) Q)
    (State (setReg d RBX (W 0)) (addrOf h (site+6+2)))).
  replace (site+6+2)%nat with (site+8)%nat by lia; rewrite <-(status_abort_label Layout).
  eapply abort_result_run_frame; [exact Count|exact Space|exact Layout|exact Finish| |apply plain_error_outcome,Plain|exact Predicate].
  eapply caller_saved_frame with (d:=d); [reflexivity|reflexivity|exact Saved].
Qed.
Print Assumptions exhausted_run_frame.
Print Assumptions plain_error_run_frame.
End AguaLTrampolineErrorFrame.
