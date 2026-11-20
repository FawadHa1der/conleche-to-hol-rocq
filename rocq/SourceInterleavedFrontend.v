(** Original Fast input through the pinned prelude, computed phase A, and
    a terminating pool whose publication operations can interleave. *)
From ConLeche Require Import SourceInterleavedPool SourceScheduledFrontend SourcePreparation
 SourcePreludeParse SourceFastFrontend CoreKnot ExportFastDriver.
Unset Implicit Arguments.
Module SourceInterleavedFrontend.
Local Opaque CoreKnot.checkFuel SourcePreludeParse.declarations ExportFastDriver.parseChunks.
Definition run mode pins chunks missing hash parts jobs:=
 match SourceFastFrontend.declarationsOf(ExportFastDriver.parseChunks chunks)with
 |inl err=>inl(SourceScheduledFrontend.ParseFailure err)
 |inr ds=>SourceScheduledFrontend.checkResult(SourceInterleavedPool.executed mode CoreKnot.checkFuel pins missing
   (SourcePreparation.prepare SourcePreludeParse.declarations ds)hash parts jobs)end.
Theorem exact mode pins chunks missing hash parts jobs:
 run mode pins chunks missing hash parts jobs=SourceScheduledFrontend.run mode pins chunks missing hash parts jobs.
Proof.
 unfold run,SourceScheduledFrontend.run,SourceScheduledFrontend.executed,SourceScheduledFrontend.executedPrepared.
 destruct(SourceFastFrontend.declarationsOf(ExportFastDriver.parseChunks chunks));[reflexivity|].
 rewrite SourceInterleavedPool.exact;reflexivity.
Qed.
Theorem chunks mode pins original missing hash parts jobs out:0<parts->
 run mode pins original missing hash parts jobs=inr out->SourceFastFrontend.run mode pins original=inr out.
Proof. rewrite exact;apply SourceScheduledFrontend.chunks. Qed.
End SourceInterleavedFrontend.
Print Assumptions SourceInterleavedFrontend.exact.
Print Assumptions SourceInterleavedFrontend.chunks.
