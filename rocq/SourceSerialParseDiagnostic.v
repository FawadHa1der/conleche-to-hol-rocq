(** A real failed file parse always reaches a concrete source diagnostic.
    The typed read contract supplies valid bytes, so the renderer's None
    branch in SourceParseFailureIO is unreachable on this execution path. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportLocated ExportFastDriver ExportSerialTrace SourceSerialIO
 SourceParseOutput SourceParseFailureIO SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceSerialParseDiagnostic.
Lemma reads_bytes chunk reads:Forall(fun bytes=>length bytes<=chunk /\ Forall(fun b=>b<256)bytes)reads->
 Forall(fun b=>b<256)(concatBytes(ExportSerialTrace.input reads)).
Proof.
 intro Bounded;apply ExportSerialTrace.input_bounded;induction Bounded;cbn[concatBytes];
 [constructor|apply Forall_app;split;[exact(proj2 H)|exact IHBounded]].
Qed.
Theorem rendered path chunk events reason mode:
 Runs(SourceSerialIO.file ExportLocated.addressSpace path chunk)events(Normal(inl reason))->
 exists line code,SourceParseOutput.output path mode reason=Some(line,code).
Proof.
 intro Run;destruct(SourceSerialIO.file_normal _ _ _ _ _ Run)as[h[reads[Trace[Bounded Parse]]]].
 apply(SourceParseFailureIO.rendered(ExportSerialTrace.input reads)path mode reason);
 [eapply reads_bytes;exact Bounded|exact Parse].
Qed.
End SourceSerialParseDiagnostic.
Print Assumptions SourceSerialParseDiagnostic.rendered.
