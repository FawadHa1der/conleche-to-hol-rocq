(** All status destinations are derived from the emitted trampoline
    directives and Host label-size laws, including the fall-through abort. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext
  AguaLTrampolineParts AguaLTrampolineStatus AguaLTrampolineLayout.
Import ListNotations X64Words X64 X64Parse X64Layout AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext
  AguaLTrampolineParts AguaLTrampolineStatus AguaLTrampolineLayout.
Open Scope string_scope.
Set Implicit Arguments.
Module AguaLTrampolineStatusLayout.
Lemma label_offset prog (h:Host prog) block site j name : Segment prog site block -> nth_error block j=Some (Label name) ->
  labels (hostExecutable h) name=addrOf h (site+j+1).
Proof.
  intros S At; pose proof (S j (Label name) At) as Present.
  rewrite (@labelAt prog h (site+j) name Present).
  rewrite <-(@labelSizeZero prog h (site+j) name Present); f_equal; lia.
Qed.
Record StatusLayout prog (h:Host prog) entry site : Prop := {
  status_call : Segment prog site [Instruction (Call (functionLabel entry))];
  status_ok_jump : Segment prog (site+1) [Instruction (Jump "ca_ok")];
  status_exhausted : Segment prog (site+3) (statusJump 1);
  status_error_prefix : Segment prog (site+6) [movRI RBX (W 0);Label "ca_abort"];
  status_abort : Segment prog (site+8) abortStatus;
  status_exhausted_label : labels (hostExecutable h) "ca_exhausted"=addrOf h (site+3);
  status_error_label : labels (hostExecutable h) "ca_error"=addrOf h (site+6);
  status_abort_label : labels (hostExecutable h) "ca_abort"=addrOf h (site+8);
  status_finish_label : labels (hostExecutable h) "ca_finish"=addrOf h (site+11);
  status_finish_fallthrough : addrOf h (site+10)=addrOf h (site+11)
}.
Theorem status_layout prog (h:Host prog) entry site : Segment prog site (statusCode entry) -> StatusLayout h entry site.
Proof.
  intro Code; constructor.
  - replace site with (site+0)%nat by lia; eapply segment_offset; [exact Code|reflexivity].
  - eapply segment_offset; [exact Code|reflexivity].
  - eapply segment_slice; [exact Code|]. intros [|[|j]] d E; [exact E|exact E|destruct j; discriminate].
  - eapply segment_slice; [exact Code|]. intros [|[|j]] d E; [exact E|exact E|destruct j; discriminate].
  - eapply segment_slice; [exact Code|]. intros [|[|j]] d E; [exact E|exact E|destruct j; discriminate].
  - replace (site+3)%nat with (site+2+1)%nat by lia; eapply label_offset; [exact Code|reflexivity].
  - replace (site+6)%nat with (site+5+1)%nat by lia; eapply label_offset; [exact Code|reflexivity].
  - replace (site+8)%nat with (site+7+1)%nat by lia; eapply label_offset; [exact Code|reflexivity].
  - replace (site+11)%nat with (site+10+1)%nat by lia; eapply label_offset; [exact Code|reflexivity].
  - symmetry; replace (site+11)%nat with (Datatypes.S (site+10)) by lia; apply labelSizeZero with (l:="ca_finish"); apply Code; reflexivity.
Qed.
Print Assumptions status_layout.
End AguaLTrampolineStatusLayout.
