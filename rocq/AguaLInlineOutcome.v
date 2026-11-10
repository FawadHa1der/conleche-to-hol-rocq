(** Transport the concrete external machine result through the proved
    inliner refinement. Machine fuel exhaustion retains its explicit status;
    successful values, final heap and every non-fuel error remain exact. *)
From ConLeche Require Import AguaL X64 AguaLCompilerOutcome AguaLTrampolineExit AguaLInlineRun.
Import AguaL X64 AguaLCompilerOutcome AguaLTrampolineExit AguaLInlineRun.
Set Implicit Arguments.
Module AguaLInlineOutcome.
Theorem outcome_run_ref G source target d : RunRef source target ->
  ProgramOutcome G target d -> ProgramOutcome G source d.
Proof.
  intros Ref [Fuel|Outcome]; [left; exact Fuel|right].
  destruct target as [[vs m]|err]; [cbn [RunRef] in Ref; rewrite Ref; exact Outcome|].
  destruct err; [contradiction| | |]; cbn [RunRef] in Ref; rewrite Ref; exact Outcome.
Qed.
Theorem returned_run_ref G sp original destination source target s : RunRef source target ->
  ReturnedAt G sp original destination target s -> ReturnedAt G sp original destination source s.
Proof.
  intros Ref [PC Return]; split; [exact PC|].
  destruct Return; constructor; try assumption; eapply outcome_run_ref; eassumption.
Qed.
Theorem eventually_returned_ref executable G sp original destination source target s : RunRef source target ->
  Eventually executable (ReturnedAt G sp original destination target) s ->
  Eventually executable (ReturnedAt G sp original destination source) s.
Proof. intros Ref Run; eapply eventually_weaken; [intros t Return; eapply returned_run_ref; eassumption|exact Run]. Qed.
Print Assumptions eventually_returned_ref.
End AguaLInlineOutcome.
