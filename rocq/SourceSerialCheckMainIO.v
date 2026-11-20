(** Actual checkMain serial control: initial clock, pinned prelude, one
    streaming parse, prepareD receipts, timed complete driver, then verdict.
    Pins are explicit; the CLI endpoint supplies the committed pin sets.
    There is no diagnostic reparse and stdout counts only file records. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax Frontend ExportLocated ExportFastDriver ExportSerialTrace
 SourceFastFrontend SourcePreludeParse SourcePreparation SourcePreparationOutput SourceAcceptedOutput
 SourceParseOutput SourceParseFailureIO SourceDriverDiagnostic SourceDiagnosticComplete SourceSerialDeclsComplete
 SourceOutputIO SourceSerialIO SourceSerialIOControl SourceIOEffects SourceIOTraceFacts SourceIOControl SourceIORequestFacts.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourceSerialCheckMainIO.
Module P:=SourceProcessEffects.SourceProcessEffects.
Module D:=SourceDriverDiagnostic.
Module Prep:=SourcePreparation.
Local Opaque SourceSerialDeclsComplete.run SourceDiagnosticComplete.declarations
 ExportFastDriver.parseChunks SourceFastFrontend.builtinPreludeE SourcePreludeParse.declarations.
Definition chunkSize:=4194304.
Definition progress stride parsed prepared tParse t0:Program unit:=
 match SourcePreparationOutput.parsed stride parsed prepared tParse t0 with
 |None=>Return tt|Some line=>bind(SourceOutputIO.stderr line)(fun _=>
 bind(request(UnitOp P.GetStderr))(fun _=>request(UnitOp P.FlushStderr)))end.
Definition verdict mode ds(parsed:list Declaration)t0(result:D.Result Env):Program nat:=match result with
 |inr _=>SourceOutputIO.result false(SourceAcceptedOutput.line mode(length parsed))0
 |inl error=>bind(request MonoMs)(fun now=>SourceOutputIO.result true(D.stderr mode ds error now t0)(D.code error))end.
Definition afterParsed mode pins stride noMark t0 pre parsed:Program nat:=
 let prepared:=Prep.prepareD pre parsed in let ds:=Prep.declarations prepared in
 bind(SourceOutputIO.optional(SourcePreparationOutput.hoisted prepared))(fun _=>
 bind(request MonoMs)(fun tParse=>bind(progress stride parsed prepared tParse t0)(fun _=>
 bind(request(UnitOp P.GetStderr))(fun _=>
 bind(SourceSerialDeclsComplete.run mode pins stride(length ds)t0 tParse noMark ds)
 (verdict mode ds parsed t0))))).
Definition afterParse mode pins path stride noMark t0 pre(result:ExportLocated.Result StateD):Program nat:=match result with
 |inl reason=>SourceParseFailureIO.parse path mode reason
 |inr st=>afterParsed mode pins stride noMark t0 pre(st_decls st)end.
Definition fromPrelude mode pins path stride noMark t0(prelude:ExportLocated.Result(list Declaration)):Program nat:=match prelude with
 |inl reason=>SourceParseFailureIO.prelude mode reason
 |inr pre=>bind(SourceSerialIO.file ExportLocated.addressSpace path chunkSize)(afterParse mode pins path stride noMark t0 pre)end.
Definition run mode pins path stride noMark:Program nat:=bind(request MonoMs)(fun t0=>
 fromPrelude mode pins path stride noMark t0 SourceFastFrontend.builtinPreludeE).
Theorem verdict_normal mode ds parsed t0 result events code:
 Runs(verdict mode ds parsed t0 result)events(Normal code)->
 code<4 /\ (code=0->exists env,result=inr env).
Proof.
 destruct result as[error|env];intro Run.
 - destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoMs _ _ _ Run)as[now[rest[E[G Printed]]]].
   pose proof(SourceOutputIO.result_normal true(D.stderr mode ds error now t0)(D.code error)rest code Printed)as Code.
   rewrite Code;destruct(D.range error)as[Bound Nonzero];split;[exact Bound|intro Zero;contradiction].
 - pose proof(SourceOutputIO.result_normal false(SourceAcceptedOutput.line mode(length parsed))0 events code Run)as Code.
   rewrite Code;split;[lia|intro;exists env;reflexivity].
Qed.
Theorem parsed_normal mode pins stride noMark t0 pre parsed events code:
 Runs(afterParsed mode pins stride noMark t0 pre parsed)events(Normal code)->
 code<4 /\ (code=0->exists env,
 SourceDiagnosticComplete.declarations mode pins(Prep.declarations(Prep.prepareD pre parsed))=inr env).
Proof.
 intro Run;destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Run)as[u[e1[e2[E1[Hoisted Clock]]]]].
 destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoMs _ _ _ Clock)as[tParse[e3[E2[G2 Progress]]]].
 destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Progress)as[v[e4[e5[E3[Progressed Stderr]]]]].
 destruct(SourceIORequestFacts.bind_normal_inv _ UnitKind(UnitOp P.GetStderr)_ _ _ Stderr)as[w[e6[E4[G4 Driver]]]].
 destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Driver)as[result[e7[e8[E5[Checked Printed]]]]].
 destruct(verdict_normal mode _ parsed t0 result e8 code Printed)as[Bound Accepted];split;[exact Bound|].
 intro Zero;destruct(Accepted Zero)as[env Result];subst result;exists env.
 eapply SourceSerialDeclsComplete.accepted;exact Checked.
Qed.
Theorem after_parse_normal mode pins path stride noMark t0 pre result events code:
 Runs(afterParse mode pins path stride noMark t0 pre result)events(Normal code)->
 code<4 /\ (code=0->exists st env,result=inr st /\
 SourceDiagnosticComplete.declarations mode pins(Prep.declarations(Prep.prepareD pre(st_decls st)))=inr env).
Proof.
 destruct result as[reason|st];intro Run.
 - pose proof(SourceParseFailureIO.parse_normal path mode reason events code Run)as Code.
   rewrite Code;split;[apply SourceParseOutput.code_range|intro Zero;exfalso;exact(SourceParseOutput.nonzero _ Zero)].
 - destruct(parsed_normal mode pins stride noMark t0 pre(st_decls st)events code Run)as[Bound Accepted].
   split;[exact Bound|intro Zero;destruct(Accepted Zero)as[env Checked];exists st,env;split;[reflexivity|exact Checked]].
Qed.
Theorem accepted mode pins path stride noMark events:
 Runs(run mode pins path stride noMark)events(Normal 0)->
 exists t0 h reads suffix st env,
 events=Response MonoMs(inr t0)::((Response(OpenRead path)(inr h)::SourceSerialIO.trace h chunkSize reads)++suffix) /\
 Forall(fun bytes=>length bytes<=chunkSize /\ Forall(fun b=>b<256)bytes)reads /\
 ExportFastDriver.parseChunks(ExportSerialTrace.input reads)=inr st /\
 SourceDiagnosticComplete.declarations mode pins
 (Prep.declarations(Prep.prepareD SourcePreludeParse.declarations(st_decls st)))=inr env.
Proof.
 unfold run;rewrite SourceFastFrontend.builtin_parsed;intro Run.
 destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoMs _ _ _ Run)as[t0[rest[E1[G1 Next]]]].
 destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Next)as[result[before[after[E2[File Parsed]]]]].
 destruct(after_parse_normal mode pins path stride noMark t0 SourcePreludeParse.declarations result after 0 Parsed)
 as[Bound Accepted];destruct(Accepted eq_refl)as[st[env[Result Checked]]];subst result.
 destruct(SourceSerialIO.file_normal ExportLocated.addressSpace path chunkSize before(inr st)File)as[h[reads[Trace[Bytes Parse]]]].
 exists t0,h,reads,after,st,env;split;[rewrite E1,E2,Trace;reflexivity|].
 split;[exact Bytes|split;[exact Parse|exact Checked]].
Qed.
Theorem code_range mode pins path stride noMark events code:
 Runs(run mode pins path stride noMark)events(Normal code)->code<4.
Proof.
 unfold run;rewrite SourceFastFrontend.builtin_parsed;intro Run.
 destruct(SourceIORequestFacts.bind_normal_inv _ NatKind MonoMs _ _ _ Run)as[t0[rest[E1[G1 Next]]]].
 destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Next)as[result[before[after[E2[File Parsed]]]]].
 exact(proj1(after_parse_normal mode pins path stride noMark t0 SourcePreludeParse.declarations result after code Parsed)).
Qed.
Theorem progress_no_exit stride parsed prepared tParse t0:NoExit(progress stride parsed prepared tParse t0).
Proof.
 unfold progress;destruct(SourcePreparationOutput.parsed stride parsed prepared tParse t0);[|constructor].
 apply no_exit_bind;[apply SourceOutputIO.stderr_no_exit|intro].
 apply no_exit_bind;[apply(no_exit_request UnitKind)|intro;apply(no_exit_request UnitKind)].
Qed.
Theorem verdict_no_exit mode ds parsed t0 result:NoExit(verdict mode ds parsed t0 result).
Proof.
 destruct result;[apply no_exit_bind;[apply(no_exit_request NatKind)|intro;apply SourceOutputIO.result_no_exit]|
 apply SourceOutputIO.result_no_exit].
Qed.
Theorem parsed_no_exit mode pins stride noMark t0 pre parsed:NoExit(afterParsed mode pins stride noMark t0 pre parsed).
Proof.
 apply no_exit_bind;[apply SourceOutputIO.optional_no_exit|intro].
 apply no_exit_bind;[apply(no_exit_request NatKind)|intro tParse].
 apply no_exit_bind;[apply progress_no_exit|intro].
 apply no_exit_bind;[apply(no_exit_request UnitKind)|intro].
 apply no_exit_bind;[apply SourceSerialDeclsComplete.no_exit|intro;apply verdict_no_exit].
Qed.
Theorem after_parse_no_exit mode pins path stride noMark t0 pre result:
 NoExit(afterParse mode pins path stride noMark t0 pre result).
Proof. destruct result;[apply SourceParseFailureIO.parse_no_exit|apply parsed_no_exit]. Qed.
Theorem no_exit mode pins path stride noMark:NoExit(run mode pins path stride noMark).
Proof.
 unfold run;rewrite SourceFastFrontend.builtin_parsed;apply no_exit_bind;[apply(no_exit_request NatKind)|intro].
 apply no_exit_bind;[apply SourceSerialIOControl.file_no_exit|intro;apply after_parse_no_exit].
Qed.
End SourceSerialCheckMainIO.
Print Assumptions SourceSerialCheckMainIO.accepted.
Print Assumptions SourceSerialCheckMainIO.code_range.
Print Assumptions SourceSerialCheckMainIO.no_exit.
