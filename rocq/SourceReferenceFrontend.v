(** Original Fast chunks, pinned prelude and the normal reference-protocol
    pool semantics. Task/IO/atomic machine linkage is an explicit boundary. *)
From ConLeche Require Import SourceReferencePool SourceScheduledFrontend SourcePreparation
 SourcePreludeParse SourceFastFrontend CoreKnot ExportFastDriver.
Unset Implicit Arguments.
Module SourceReferenceFrontend.
Local Opaque CoreKnot.checkFuel SourcePreludeParse.declarations ExportFastDriver.parseChunks.
Definition run mode pins chunks missing hash parts jobs outcome:Prop:=
 match SourceFastFrontend.declarationsOf(ExportFastDriver.parseChunks chunks)with
 |inl err=>outcome=inl(SourceScheduledFrontend.ParseFailure err)
 |inr ds=>exists result,SourceReferencePool.run mode CoreKnot.checkFuel pins missing
   (SourcePreparation.prepare SourcePreludeParse.declarations ds)hash parts jobs result /\
   outcome=SourceScheduledFrontend.checkResult result end.
Theorem exact mode pins chunks missing hash parts jobs outcome:
 run mode pins chunks missing hash parts jobs outcome->SourceScheduledFrontend.run mode pins chunks missing hash parts jobs=outcome.
Proof.
 unfold run,SourceScheduledFrontend.run,SourceScheduledFrontend.executed,SourceScheduledFrontend.executedPrepared.
 destruct(SourceFastFrontend.declarationsOf(ExportFastDriver.parseChunks chunks))as[error|ds].
 - intro Equal;symmetry;exact Equal.
 - intros[result[Run Equal]];rewrite(SourceReferencePool.exact mode CoreKnot.checkFuel pins missing _ hash parts jobs result Run).
   symmetry;exact Equal.
Qed.
Theorem chunks mode pins original missing hash parts jobs out:0<parts->
 run mode pins original missing hash parts jobs(inr out)->SourceFastFrontend.run mode pins original=inr out.
Proof.
 intros Parts Run;apply(SourceScheduledFrontend.chunks mode pins original missing hash parts jobs out Parts).
 exact(exact mode pins original missing hash parts jobs(inr out)Run).
Qed.
End SourceReferenceFrontend.
Print Assumptions SourceReferenceFrontend.chunks.
