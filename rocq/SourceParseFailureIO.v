(** Source checkMain parse/prelude errors use the total renderer on actual
    parser outputs. None describes malformed internal error syntax only;
    the parser invariant below proves that branch unreachable after reads. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import Frontend ExportLocated ExportFastDriver ExportFastDiagnostic ExportFastDiagnosticTotal
 ExportDiagnosticRender SourceParseOutput SourceAcceptedOutput SourceStats SourceOutputIO
 SourceIOEffects SourceIOTraceFacts.
Import ListNotations SourceIOEffects SourceIOTraceFacts.
Unset Implicit Arguments.
Module SourceParseFailureIO.
Module D:=ExportDiagnosticRender.
Definition preludeLine mode diagnostic:=SourceStats.text("con-leche: the built-in prelude "%string)++
 (match D.class diagnostic with
 |ExportLocated.Internal=>SourceStats.text("does not parse (line "%string)++SourceStats.digits(D.line diagnostic)++
   SourceStats.text(": "%string)++D.message diagnostic
 |ExportLocated.Declined=>SourceStats.text("is unsupported ("%string)++D.message diagnostic
 |ExportLocated.Invalid=>SourceStats.text("contradicts itself ("%string)++D.message diagnostic end)++
 SourceStats.text("); regenerate it with `lake exe natop-pins-export` ("%string)++SourceAcceptedOutput.modeTag mode++SourceStats.text(")"%string)++[10].
Definition prelude mode reason:Program nat:=match ExportFastDiagnostic.render reason with
 |None=>Panic[]|Some diagnostic=>SourceOutputIO.result true(preludeLine mode diagnostic)3 end.
Definition parse path mode reason:Program nat:=match SourceParseOutput.output path mode reason with
 |None=>Panic[]|Some(line,code)=>SourceOutputIO.result true line code end.
Theorem prelude_normal mode reason events code:
 Runs(prelude mode reason)events(Normal code)->code=3.
Proof. unfold prelude;destruct(ExportFastDiagnostic.render reason);[apply SourceOutputIO.result_normal|intro Run;inversion Run]. Qed.
Theorem parse_normal path mode reason events code:
 Runs(parse path mode reason)events(Normal code)->code=SourceParseOutput.code(ExportLocated.classification reason).
Proof.
 unfold parse;destruct(SourceParseOutput.output path mode reason)as[[line status]|]eqn:Output;
 [|intro Run;inversion Run].
 intro Run;rewrite(SourceOutputIO.result_normal true line status events code Run).
 exact(SourceParseOutput.classification path mode reason line status Output).
Qed.
Theorem rendered input path mode reason:
 Forall(fun c=>c<256)(concatBytes input)->ExportFastDriver.parseChunks input=inl reason->
 exists line code,SourceParseOutput.output path mode reason=Some(line,code).
Proof.
 intros Bytes Failed;destruct(ExportFastDiagnosticTotal.failure_message input reason Bytes Failed)as[d[Render _]].
 exists(SourceParseOutput.stderr path mode d),(SourceParseOutput.code(D.class d));unfold SourceParseOutput.output;rewrite Render;reflexivity.
Qed.
Theorem parse_no_exit path mode reason:NoExit(parse path mode reason).
Proof. unfold parse;destruct(SourceParseOutput.output path mode reason)as[[line code]|];[apply SourceOutputIO.result_no_exit|constructor]. Qed.
Theorem prelude_no_exit mode reason:NoExit(prelude mode reason).
Proof. unfold prelude;destruct(ExportFastDiagnostic.render reason);[apply SourceOutputIO.result_no_exit|constructor]. Qed.
End SourceParseFailureIO.
Print Assumptions SourceParseFailureIO.parse_normal.
Print Assumptions SourceParseFailureIO.rendered.
