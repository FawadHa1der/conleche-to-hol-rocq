(** Pinned prelude, serial file acquisition, actual Fast parse, preparation,
    and the complete diagnostic declaration checker in one source program.
    File exceptions propagate; parse/check failures remain ordinary reports.
    checkMain's timing, telemetry and output effects are subsequent layers. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Frontend ExportLocated ExportFastDriver ExportSerialTrace
 SourceFastFrontend SourcePreludeParse SourcePreparation SourceDiagnosticComplete SourceDiagnosticFrontend SourceIOEffects SourceSerialIO.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceDiagnosticSerialIO.
Module F:=SourceDiagnosticFrontend.
Local Opaque ExportFastDriver.parseChunksAt ExportFastDriver.parseChunks SourcePreludeParse.declarations
 ExportLocated.addressSpace F.afterParse SourceFastFrontend.builtinPreludeE
 ExportFastDriver.parseBytes.
Definition fileRead (path:Text)(chunk:nat):Program(ExportLocated.Result StateD):=
 SourceSerialIO.file ExportLocated.addressSpace path chunk.
Definition reportRead mode pins pre (result:ExportLocated.Result StateD):Program F.Report:=
 Return(F.afterParse mode pins pre result).
Definition fromPrelude (mode:Syntax.CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet)(path:Text)(chunk:nat)
 (prelude:ExportLocated.Result(list Syntax.Declaration)):Program F.Report:=match prelude with
 |inl reason=>Return(F.PreludeFailed reason)
 |inr pre=>SourceIOEffects.bind(fileRead path chunk)(reportRead mode pins pre)end.
Definition run mode pins path chunk:=fromPrelude mode pins path chunk SourceFastFrontend.builtinPreludeE.
Theorem observed mode pins path chunk events report:
 Runs(run mode pins path chunk)events(Normal report)->
 exists h reads,
 events=Response(OpenRead path)(inr h)::SourceSerialIO.trace h chunk reads /\
 Forall(fun bytes=>length bytes<=chunk /\ Forall(fun b=>b<256)bytes)reads /\
 report=F.run mode pins(ExportSerialTrace.input reads).
Proof.
 unfold run;rewrite SourceFastFrontend.builtin_parsed;unfold fromPrelude,fileRead,reportRead;intro Run.
 destruct(bind_normal_inv _ _ _ _ _ _ Run)as[result[before[after[Events[Parsed Finished]]]]].
 inversion Finished;subst report after;rewrite app_nil_r in Events;subst events.
 destruct(SourceSerialIO.file_normal _ _ _ _ _ Parsed)as[h[reads[Trace[Bounded Result]]]].
 exists h,reads;split;[exact Trace|split;[exact Bounded|]].
 unfold F.run;rewrite SourceFastFrontend.builtin_parsed.
 change(F.afterParse mode pins SourcePreludeParse.declarations result=
 F.afterParse mode pins SourcePreludeParse.declarations(ExportFastDriver.parseChunksAt ExportLocated.addressSpace(ExportSerialTrace.input reads))).
 rewrite Result;reflexivity.
Qed.
Theorem executed mode pins path chunk h reads result:
 Forall(fun bytes=>length bytes<=chunk /\ Forall(fun b=>b<256)bytes)reads->
 ExportSerialTrace.Runs ExportLocated.addressSpace StateD_init[]0 0 reads result->
 Runs(run mode pins path chunk)
 (Response(OpenRead path)(inr h)::SourceSerialIO.trace h chunk reads)
 (Normal(F.run mode pins(ExportSerialTrace.input reads))).
Proof.
 intros Bounded Parsed;unfold run;rewrite SourceFastFrontend.builtin_parsed.
 pose proof(SourceSerialIO.file_runs _ path h chunk reads result Bounded Parsed)as File.
 pose proof(ExportSerialTrace.initial_result _ reads result Parsed)as Result.
 unfold F.run;rewrite SourceFastFrontend.builtin_parsed.
 change(Runs(bind(SourceSerialIO.file ExportLocated.addressSpace path chunk)
 (fun result=>Return(F.afterParse mode pins SourcePreludeParse.declarations result)))
 (Response(OpenRead path)(inr h)::SourceSerialIO.trace h chunk reads)
 (Normal(F.afterParse mode pins SourcePreludeParse.declarations
 (ExportFastDriver.parseChunksAt ExportLocated.addressSpace(ExportSerialTrace.input reads))))).
 rewrite Result,<-(app_nil_r(Response(OpenRead path)(inr h)::SourceSerialIO.trace h chunk reads)).
 eapply bind_normal;[exact File|constructor].
Qed.
Theorem checker_result mode pins path chunk events parsed prepared verdict:
 Runs(run mode pins path chunk)events(Normal(F.Checked parsed prepared verdict))->
 SourceDiagnosticComplete.declarations mode pins(SourcePreparation.declarations prepared)=verdict.
Proof.
 intro Run;destruct(observed mode pins path chunk events _ Run)as[h[reads[Trace[Bounded Report]]]].
 symmetry in Report;destruct(F.checked mode pins _ parsed prepared verdict Report)as[st[Parsed[Records[Prepared Verdict]]]].
 symmetry;exact Verdict.
Qed.
End SourceDiagnosticSerialIO.
Print Assumptions SourceDiagnosticSerialIO.observed.
Print Assumptions SourceDiagnosticSerialIO.executed.
Print Assumptions SourceDiagnosticSerialIO.checker_result.
