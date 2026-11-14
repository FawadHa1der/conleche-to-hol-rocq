(** Actual Fast-parser failures produce exact source diagnostic bytes and
    valid pure Strings, with all dynamic rendering premises discharged. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ScanTypes ExportLocated ExportFastDriver ExportDiagnosticRender ExportFastDiagnostic ExportFastErrorData DisplayMessage DisplayFailureMessages StringStorage.
Unset Implicit Arguments.
Module ExportByteDiagnostic.
Definition message e:=match DisplayFailureMessages.render e with
 |None=>None|Some f=>option_map(fun bytes=>ExportDiagnosticRender.mkDiagnostic
   (DisplayFailureMessages.class f)bytes(DisplayFailureMessages.line f))
   (DisplayMessage.bytes(DisplayFailureMessages.body f))end.
Definition show e:=match DisplayFailureMessages.render e with
 |None=>None|Some f=>DisplayMessage.bytes(DisplayFailureMessages.show f)end.
Lemma message_encoded e f:DisplayFailureMessages.render e=Some f->
 DisplayMessage.Valid(DisplayFailureMessages.body f)->message e=
 Some(ExportDiagnosticRender.mkDiagnostic(DisplayFailureMessages.class f)
  (StringStorage.Encoded(DisplayMessage.characters(DisplayFailureMessages.body f)))(DisplayFailureMessages.line f)).
Proof. intros R V;unfold message;rewrite R,DisplayMessage.encoded by assumption;reflexivity. Qed.
Lemma show_encoded e f:DisplayFailureMessages.render e=Some f->
 DisplayMessage.Valid(DisplayFailureMessages.body f)->show e=
 Some(StringStorage.Encoded(ExportDiagnosticRender.showError(DisplayFailureMessages.source f))).
Proof.
 intros R V;unfold show;rewrite R,DisplayMessage.encoded by(apply DisplayFailureMessages.show_valid;assumption).
 rewrite DisplayFailureMessages.show_source;reflexivity.
Qed.
Theorem failure_output input reason:Forall(fun c=>c<256)(Frontend.concatBytes input)->
 ExportFastDriver.parseChunks input=inl reason->exists diagnostic body output,
 ExportFastDiagnostic.render reason=Some diagnostic/\
 message reason=Some(ExportDiagnosticRender.mkDiagnostic(ExportDiagnosticRender.class diagnostic)body(ExportDiagnosticRender.line diagnostic))/\
 show reason=Some output/\body=StringStorage.Encoded(ExportDiagnosticRender.message diagnostic)/\
 output=StringStorage.Encoded(ExportDiagnosticRender.showError diagnostic)/\
 StringStorage.Valid body/\StringStorage.Valid output/\
 ExportDiagnosticRender.class diagnostic=ExportLocated.classification reason/\
 ExportDiagnosticRender.line diagnostic=ExportLocated.position reason.
Proof.
 intros Bytes Run.
 destruct(DisplayFailureMessages.rendered_valid reason(ExportFastErrorData.failure input reason Bytes Run))as[f[Form Valid]].
 assert(Render:ExportFastDiagnostic.render reason=Some(DisplayFailureMessages.source f)).
 {pose proof(DisplayFailureMessages.rendered_source reason)as R;rewrite Form in R;exact(eq_sym R). }
 exists(DisplayFailureMessages.source f),
 (StringStorage.Encoded(DisplayMessage.characters(DisplayFailureMessages.body f))),
 (StringStorage.Encoded(ExportDiagnosticRender.showError(DisplayFailureMessages.source f))).
 split;[exact Render|];split;[apply message_encoded;assumption|];split;[apply show_encoded;assumption|].
 split;[reflexivity|];split;[reflexivity|];split.
 - apply StringStorage.ofList;apply DisplayMessage.scalars;assumption.
 - split.
   + apply StringStorage.ofList;rewrite <- DisplayFailureMessages.show_source;apply DisplayMessage.scalars;apply DisplayFailureMessages.show_valid;assumption.
   + split;[eapply ExportFastDiagnostic.classification|eapply ExportFastDiagnostic.line_number];exact Render.
Qed.
End ExportByteDiagnostic.
Print Assumptions ExportByteDiagnostic.failure_output.
