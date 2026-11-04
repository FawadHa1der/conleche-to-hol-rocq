(** The real exhaustion, plain-error and coded-abort instruction paths
    reach ca_finish and RET with the external source outcome. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare
  AguaL AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLStatementContract AguaLPhysicalLayout
  AguaLTrampolineStatus AguaLTrampolineStatusLayout AguaLTrampolineCaller AguaLTrampolineFinish AguaLTrampolineExit AguaLCompilerOutcome.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLStatementContract AguaLPhysicalLayout
  AguaLTrampolineStatus AguaLTrampolineStatusLayout AguaLTrampolineCaller AguaLTrampolineFinish AguaLTrampolineExit AguaLCompilerOutcome.
Open Scope string_scope.
Set Implicit Arguments.
Module AguaLTrampolineErrorPaths.
Theorem exhausted_run prog (h:Host prog) G entry np site sp original target r d :
  np=entryArguments G -> (24<=sp)%nat -> StatusLayout h entry site ->
  Segment prog (site+11) (finishCode (layoutTable G) np) -> CallerSaved G sp original target d ->
  Eventually (hostExecutable h) (ReturnedAt G sp original target r) (State d (labels (hostExecutable h) "ca_exhausted")).
Proof.
  intros Count Space Layout Finish Saved; rewrite (status_exhausted_label Layout).
  eapply (@status_jump_correct 1 d prog h (site+3) d); [exact (status_exhausted Layout)|reflexivity|].
  intros u ->; rewrite (status_finish_label Layout); eapply finish_run;
    [exact Count|exact Space| |apply exhausted_outcome|exact Finish].
  eapply caller_saved_frame with (d:=d); [reflexivity|reflexivity|exact Saved].
Qed.
Theorem abort_result_run prog (h:Host prog) G entry np site sp original target r d :
  np=entryArguments G -> (24<=sp)%nat -> StatusLayout h entry site ->
  Segment prog (site+11) (finishCode (layoutTable G) np) -> CallerSaved G sp original target d ->
  OutcomeRel G r (abortState d) ->
  Eventually (hostExecutable h) (ReturnedAt G sp original target r) (State d (labels (hostExecutable h) "ca_abort")).
Proof.
  intros Count Space Layout Finish Saved Outcome; rewrite (status_abort_label Layout).
  eapply (@abort_status_correct d prog h (site+8) d); [exact (status_abort Layout)|reflexivity|].
  intros u ->; change (Eventually (hostExecutable h) (ReturnedAt G sp original target r) (State (abortState d) (addrOf h (site+8+2)))).
  replace (site+8+2)%nat with (site+10)%nat by lia; rewrite (status_finish_fallthrough Layout).
  eapply finish_run; [exact Count|exact Space| |right; exact Outcome|exact Finish].
  eapply caller_saved_frame with (d:=d); [reflexivity|reflexivity|exact Saved].
Qed.
Theorem aborted_run prog (h:Host prog) G entry np site sp original target value d :
  np=entryArguments G -> (24<=sp)%nat -> StatusLayout h entry site ->
  Segment prog (site+11) (finishCode (layoutTable G) np) -> CallerSaved G sp original target d -> regs d RBX=value ->
  Eventually (hostExecutable h) (ReturnedAt G sp original target (AguaL.Error (AguaL.Aborted value)))
    (State d (labels (hostExecutable h) "ca_abort")).
Proof. intros; eapply abort_result_run; eauto using aborted_outcome. Qed.
Lemma error_prefix_correct d : Triple [movRI RBX (W 0);Label "ca_abort"] (fun u=>u=d) (fun u=>u=setReg d RBX (W 0)).
Proof.
  change (Triple ([movRI RBX (W 0)]++[Label "ca_abort"]) (fun u=>u=d) (fun u=>u=setReg d RBX (W 0))).
  eapply triple_app; [apply move_immediate_exact|apply label_triple].
Qed.
Theorem plain_error_run prog (h:Host prog) G entry np site sp original target e d :
  np=entryArguments G -> (24<=sp)%nat -> StatusLayout h entry site ->
  Segment prog (site+11) (finishCode (layoutTable G) np) -> CallerSaved G sp original target d -> PlainError e ->
  Eventually (hostExecutable h) (ReturnedAt G sp original target (AguaL.Error e))
    (State d (labels (hostExecutable h) "ca_error")).
Proof.
  intros Count Space Layout Finish Saved Plain; rewrite (status_error_label Layout).
  eapply (@error_prefix_correct d prog h (site+6) d); [exact (status_error_prefix Layout)|reflexivity|].
  intros u ->; change (Eventually (hostExecutable h) (ReturnedAt G sp original target (AguaL.Error e))
    (State (setReg d RBX (W 0)) (addrOf h (site+6+2)))).
  replace (site+6+2)%nat with (site+8)%nat by lia; rewrite <-(status_abort_label Layout).
  eapply abort_result_run; [exact Count|exact Space|exact Layout|exact Finish| |apply plain_error_outcome,Plain].
  eapply caller_saved_frame with (d:=d); [reflexivity|reflexivity|exact Saved].
Qed.
Print Assumptions exhausted_run.
Print Assumptions plain_error_run.
End AguaLTrampolineErrorPaths.
