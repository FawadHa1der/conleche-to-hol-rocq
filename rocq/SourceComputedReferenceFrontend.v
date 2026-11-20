(** Original Fast chunks through the pinned prelude and a computed,
    terminating pool with explicit reference protocol operations. *)
From ConLeche Require Import SourceComputedReferencePool SourceReferenceFrontend SourceScheduledFrontend
 SourcePreparation SourcePreludeParse SourceFastFrontend CoreKnot ExportFastDriver.
Unset Implicit Arguments.
Module SourceComputedReferenceFrontend.
Local Opaque CoreKnot.checkFuel SourcePreludeParse.declarations ExportFastDriver.parseChunks.
Definition run mode pins chunks missing hash parts jobs:=
 match SourceFastFrontend.declarationsOf(ExportFastDriver.parseChunks chunks)with
 |inl err=>inl(SourceScheduledFrontend.ParseFailure err)
 |inr ds=>SourceScheduledFrontend.checkResult(SourceComputedReferencePool.executed mode CoreKnot.checkFuel pins missing
   (SourcePreparation.prepare SourcePreludeParse.declarations ds)hash parts jobs)end.
Theorem execution mode pins chunks missing hash parts jobs:
 SourceReferenceFrontend.run mode pins chunks missing hash parts jobs(run mode pins chunks missing hash parts jobs).
Proof.
 unfold run,SourceReferenceFrontend.run.
 destruct(SourceFastFrontend.declarationsOf(ExportFastDriver.parseChunks chunks));[reflexivity|].
 eexists;split;[apply SourceComputedReferencePool.execution|reflexivity].
Qed.
Theorem exact mode pins chunks missing hash parts jobs:
 run mode pins chunks missing hash parts jobs=SourceScheduledFrontend.run mode pins chunks missing hash parts jobs.
Proof. symmetry;apply SourceReferenceFrontend.exact,execution. Qed.
Theorem chunks mode pins original missing hash parts jobs out:0<parts->
 run mode pins original missing hash parts jobs=inr out->SourceFastFrontend.run mode pins original=inr out.
Proof. rewrite exact;apply SourceScheduledFrontend.chunks. Qed.
End SourceComputedReferenceFrontend.
Print Assumptions SourceComputedReferenceFrontend.execution.
Print Assumptions SourceComputedReferenceFrontend.exact.
Print Assumptions SourceComputedReferenceFrontend.chunks.
