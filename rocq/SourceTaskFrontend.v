(** Original input through preparation, computed checking, and the finite
    normal task coordinator. Native IO and task implementation remain separate. *)
From ConLeche Require Import SourceTaskPool SourceComputedReferenceFrontend SourceScheduledFrontend SourcePreparation
 SourcePreludeParse SourceFastFrontend CoreKnot ExportFastDriver.
Unset Implicit Arguments.
Module SourceTaskFrontend.
Local Opaque CoreKnot.checkFuel SourcePreludeParse.declarations ExportFastDriver.parseChunks.
Definition run mode pins chunks missing hash parts jobs:=
 match SourceFastFrontend.declarationsOf(ExportFastDriver.parseChunks chunks)with
 |inl err=>Some(inl(SourceScheduledFrontend.ParseFailure err))
 |inr ds=>option_map SourceScheduledFrontend.checkResult(SourceTaskPool.executed mode CoreKnot.checkFuel pins missing
   (SourcePreparation.prepare SourcePreludeParse.declarations ds)hash parts jobs)end.
Theorem exact mode pins chunks missing hash parts jobs:
 run mode pins chunks missing hash parts jobs=Some(SourceComputedReferenceFrontend.run mode pins chunks missing hash parts jobs).
Proof.
 unfold run,SourceComputedReferenceFrontend.run.
 destruct(SourceFastFrontend.declarationsOf(ExportFastDriver.parseChunks chunks));[reflexivity|].
 rewrite SourceTaskPool.exact;reflexivity.
Qed.
Theorem chunks mode pins original missing hash parts jobs out:0<parts->
 run mode pins original missing hash parts jobs=Some(inr out)->SourceFastFrontend.run mode pins original=inr out.
Proof.
 intros Parts Accepted;rewrite exact in Accepted;injection Accepted;intro Checked.
 exact(SourceComputedReferenceFrontend.chunks mode pins original missing hash parts jobs out Parts Checked).
Qed.
End SourceTaskFrontend.
Print Assumptions SourceTaskFrontend.exact.
Print Assumptions SourceTaskFrontend.chunks.
