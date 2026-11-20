(** The same pinned prelude and one actual Fast parse feed the complete
    rich checker. Retain both original records and the prepared fold records
    so success counts and failing-record locations cannot drift. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportLocated ExportFastDriver SourceFastFrontend SourcePreludeParse
 SourcePreparation SourceDiagnosticFailure SourceDiagnosticComplete.
Unset Implicit Arguments.
Module SourceDiagnosticFrontend.
Module F:=SourceDiagnosticFailure.
Module K:=SourceFastFrontend.
Local Opaque ExportFastDriver.parseChunks SourcePreludeParse.declarations.
Inductive Report:=PreludeFailed(reason:ExportLocated.Failure)|ParseFailed(reason:ExportLocated.Failure)
 |Checked(parsed:list Declaration)(prepared:SourcePreparation.Prepared)(verdict:F.Result Env).
Definition erase(report:Report):K.Failure+Env:=match report with
 |PreludeFailed reason=>inl(K.PreludeFailure reason)
 |ParseFailed reason=>inl(K.ParseFailure reason)
 |Checked _ _ verdict=>K.checkResult(F.eraseResult verdict)end.
Definition afterParse mode pins pre(result:ExportLocated.Result StateD):=match result with
 |inl reason=>ParseFailed reason
 |inr state=>let parsed:=st_decls state in let prepared:=SourcePreparation.prepareD pre parsed in
 Checked parsed prepared(SourceDiagnosticComplete.declarations mode pins(SourcePreparation.declarations prepared))end.
Definition run mode pins chunks:=match K.builtinPreludeE with
 |inl reason=>PreludeFailed reason
 |inr pre=>afterParse mode pins pre(ExportFastDriver.parseChunks chunks)end.
Theorem parse_erasure mode pins pre result:erase(afterParse mode pins pre result)=K.parseResult mode pins pre result.
Proof.
 destruct result;[reflexivity|].
 cbn[afterParse erase K.parseResult];rewrite SourceDiagnosticComplete.erasure;reflexivity.
Qed.
Theorem erasure mode pins chunks:erase(run mode pins chunks)=K.run mode pins chunks.
Proof.
 unfold run,K.run,K.preludeResult;destruct K.builtinPreludeE;[reflexivity|apply parse_erasure].
Qed.
Theorem checked mode pins chunks parsed prepared verdict:
 run mode pins chunks=Checked parsed prepared verdict->
 exists st,ExportFastDriver.parseChunks chunks=inr st /\ parsed=st_decls st /\
 prepared=SourcePreparation.prepareD SourcePreludeParse.declarations parsed /\
 verdict=SourceDiagnosticComplete.declarations mode pins(SourcePreparation.declarations prepared).
Proof.
 unfold run;rewrite K.builtin_parsed;unfold afterParse.
 destruct(ExportFastDriver.parseChunks chunks)as[reason|st]eqn:Parse;[discriminate|].
 intro Equal;inversion Equal;subst;exists st;repeat split;reflexivity.
Qed.
Theorem parse_failed mode pins chunks reason:run mode pins chunks=ParseFailed reason->
 ExportFastDriver.parseChunks chunks=inl reason.
Proof.
 unfold run;rewrite K.builtin_parsed;unfold afterParse.
 destruct(ExportFastDriver.parseChunks chunks)as[error|st]eqn:Parse;[|discriminate].
 intro Equal;inversion Equal;reflexivity.
Qed.
Theorem accepted mode pins chunks out:erase(run mode pins chunks)=inr out<->
 exists parsed prepared,run mode pins chunks=Checked parsed prepared(inr out).
Proof.
 destruct(run mode pins chunks)as[error|error|parsed prepared verdict];cbn[erase];split;intro H;try discriminate;
 try(destruct H as[ds[prepared0 Bad]];discriminate).
 - unfold F.eraseResult,K.checkResult in H;destruct verdict;[discriminate|].
   inversion H;subst;exists parsed,prepared;reflexivity.
 - destruct H as[ds[prepared0 Equal]];inversion Equal;reflexivity.
Qed.
End SourceDiagnosticFrontend.
Print Assumptions SourceDiagnosticFrontend.erasure.
Print Assumptions SourceDiagnosticFrontend.checked.
