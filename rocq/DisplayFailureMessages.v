(** Complete actual frontend messages, including source class, line, scanner
    byte offsets and the driver's distinct progress error. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import ScanTypes ScanDecimalRender ScanErrorRender ExportC ExportLocated ExportFastDriver ExportDiagnosticRender ExportFastDiagnostic ExportErrorData ExportFastErrorData DisplayMessage DisplayMessageTemplates.
Import ListNotations.
Unset Implicit Arguments.
Module DisplayFailureMessages.
Definition scan tag offset:=DisplayMessage.Append(DisplayMessage.Text(ScanErrorRender.describe tag))
 (DisplayMessage.Append(DisplayMessage.Text(" (byte "%string))
 (DisplayMessage.Append(DisplayMessage.Number offset)(DisplayMessage.Text(")"%string)))).
Record Form:=mkForm{class:ExportLocated.Verdict;body:DisplayMessage.Term;line:nat}.
Definition source f:=ExportDiagnosticRender.mkDiagnostic(class f)(DisplayMessage.characters(body f))(line f).
Definition render e:option Form:=match e with
 |ExportLocated.SizeFailure=>Some(mkForm ExportLocated.Declined
   (DisplayMessage.Append(DisplayMessage.Text("an input of "%string))
    (DisplayMessage.Append(DisplayMessage.Number ExportLocated.addressSpace)(DisplayMessage.Text(" bytes or more"%string))))0)
 |ExportLocated.Located n col reason=>match reason with
   |ExportC.ParseFailure p=>option_map(fun msg=>mkForm ExportLocated.Internal msg n)(DisplayMessageTemplates.parseError p)
   |ExportC.Invalid p=>Some(mkForm ExportLocated.Invalid(DisplayMessageTemplates.invalid p)n)
   |ExportC.Declined p=>Some(mkForm ExportLocated.Declined(DisplayMessageTemplates.declined p)n)
   |ExportC.ScanFailure tag _=>match col with
      |Some offset=>Some(mkForm ExportLocated.Internal(scan tag offset)n)
      |None=>match tag with ScanTypes.noProgress=>Some(mkForm ExportLocated.Internal
       (DisplayMessage.Text("the line scanner made no progress"%string))n)|_=>None end end end end.
Definition show f:=DisplayMessage.Append
 (DisplayMessage.Text(match class f with
  |ExportLocated.Internal=>"internal error: "%string
  |ExportLocated.Invalid=>"invalid: "%string
  |ExportLocated.Declined=>"not implemented yet: "%string end))(body f).
Local Opaque ExportLocated.addressSpace.
Lemma scan_characters tag offset:DisplayMessage.characters(scan tag offset)=ScanErrorRender.render tag offset.
Proof. unfold scan,ScanErrorRender.render;cbn[DisplayMessage.characters];rewrite ScanDecimalRender.repr_bytes;reflexivity. Qed.
Lemma scan_valid tag offset:DisplayMessage.Valid(scan tag offset).
Proof. unfold scan;cbn[DisplayMessage.Valid];auto. Qed.
Theorem rendered_source e:option_map source(render e)=ExportFastDiagnostic.render e.
Proof.
 destruct e as[n col reason|];[destruct reason as[p|p|p|tag rest]|].
 - destruct col;destruct p as[k i|k i|s|];try destruct k;reflexivity.
 - destruct col;cbn[render ExportFastDiagnostic.render ExportDiagnosticRender.render option_map source body line class].
   all: unfold source;cbn[class body line];rewrite DisplayMessageTemplates.invalid_characters;reflexivity.
 - destruct col;cbn[render ExportFastDiagnostic.render ExportDiagnosticRender.render option_map source body line class].
   all: unfold source;cbn[class body line];rewrite DisplayMessageTemplates.declined_characters;reflexivity.
 - destruct col as[offset|].
   + cbn[render ExportFastDiagnostic.render ExportDiagnosticRender.render option_map source body line class].
     unfold source;cbn[class body line];rewrite scan_characters;reflexivity.
   + destruct tag;reflexivity.
 - reflexivity.
Qed.
Lemma reconstruction number reason:ExportErrorData.Valid reason->
 exists f,render(ExportLocated.Located number None reason)=Some f/\DisplayMessage.Valid(body f).
Proof.
 intros Valid;destruct reason as[p|p|p|tag rest];cbn[ExportErrorData.Valid]in Valid;try contradiction.
 - destruct p as[k i|k i|s|];try contradiction.
   all: eexists;split;[reflexivity|].
   all: eapply DisplayMessageTemplates.parse_valid;[exact Valid|reflexivity].
 - eexists;split;[reflexivity|];apply DisplayMessageTemplates.invalid_valid;exact Valid.
 - eexists;split;[reflexivity|];apply DisplayMessageTemplates.declined_valid;exact Valid.
Qed.
Theorem rendered_valid e:ExportFastErrorData.Allowed e->exists f,render e=Some f/\DisplayMessage.Valid(body f).
Proof.
 intro Allowed;destruct Allowed.
 - eexists;split;[reflexivity|apply scan_valid].
 - apply reconstruction;assumption.
 - eexists;split;[reflexivity|exact I].
 - eexists;split;[reflexivity|cbn[DisplayMessage.Valid body];auto].
Qed.
Theorem show_source f:DisplayMessage.characters(show f)=ExportDiagnosticRender.showError(source f).
Proof. destruct f as[c term n];destruct c;reflexivity. Qed.
Theorem show_valid f:DisplayMessage.Valid(body f)->DisplayMessage.Valid(show f).
Proof. intro V;unfold show;cbn[DisplayMessage.Valid];auto. Qed.
End DisplayFailureMessages.
Print Assumptions DisplayFailureMessages.rendered_source.
Print Assumptions DisplayFailureMessages.rendered_valid.
