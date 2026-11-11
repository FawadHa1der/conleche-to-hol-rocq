(** Inlining changes the source result relation only. The actual machine
    memory predicate carried through a call is retained unchanged. *)
From ConLeche Require Import X64 AguaLTrampolineExitFrame AguaLInlineRun AguaLInlineOutcome.
Import X64 AguaLTrampolineExitFrame AguaLInlineRun AguaLInlineOutcome.
Set Implicit Arguments.
Module AguaLInlineFrame.
Theorem returned_frame_run_ref G sp original destination source target Q s :
  RunRef source target -> ReturnedWith G sp original destination target Q s ->
  ReturnedWith G sp original destination source Q s.
Proof.
  intros Ref [Return Frame]; split; [eapply returned_run_ref; eassumption|exact Frame].
Qed.
Theorem eventually_returned_frame_ref executable G sp original destination source target Q s :
  RunRef source target ->
  Eventually executable (ReturnedWith G sp original destination target Q) s ->
  Eventually executable (ReturnedWith G sp original destination source Q) s.
Proof.
  intros Ref Run; eapply eventually_weaken;
    [intros final Return; eapply returned_frame_run_ref; eassumption|exact Run].
Qed.
Print Assumptions eventually_returned_frame_ref.
End AguaLInlineFrame.
