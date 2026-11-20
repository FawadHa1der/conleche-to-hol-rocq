(** The checking lanes selected by the actual jobs setting compose with
    original Fast input and the pinned prelude. Parallel partition count is
    computed from jobs; no positive-partition premise is supplied. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceDriverPhases SourceScheduledFrontend SourcePreparation
 SourcePreludeParse SourceFastFrontend CoreKnot ExportFastDriver.
Unset Implicit Arguments.
Module SourceDriverFrontend.
Local Opaque CoreKnot.checkFuel SourcePreludeParse.declarations ExportFastDriver.parseChunks.
Definition run mode pins chunks missing hash jobs:=
 match SourceFastFrontend.declarationsOf(ExportFastDriver.parseChunks chunks)with
 |inl err=>Some(inl(SourceScheduledFrontend.ParseFailure err))
 |inr ds=>option_map SourceScheduledFrontend.checkResult(SourceDriverPhases.run mode CoreKnot.checkFuel pins missing
   (SourcePreparation.prepare SourcePreludeParse.declarations ds)hash jobs)end.
Theorem exact mode pins chunks missing hash jobs:
 run mode pins chunks missing hash jobs=Some(SourceScheduledFrontend.run mode pins chunks missing hash(Nat.max 1 jobs)jobs).
Proof.
 unfold run,SourceScheduledFrontend.run,SourceScheduledFrontend.executed,SourceScheduledFrontend.executedPrepared.
 destruct(SourceFastFrontend.declarationsOf(ExportFastDriver.parseChunks chunks));[reflexivity|].
 rewrite SourceDriverPhases.scheduled;reflexivity.
Qed.
Theorem chunks mode pins original missing hash jobs out:
 run mode pins original missing hash jobs=Some(inr out)->SourceFastFrontend.run mode pins original=inr out.
Proof.
 intro Accepted;rewrite exact in Accepted;injection Accepted;intro Checked.
 apply(SourceScheduledFrontend.chunks mode pins original missing hash(Nat.max 1 jobs)jobs out);[pose proof(Nat.le_max_l 1 jobs);lia|exact Checked].
Qed.
End SourceDriverFrontend.
Print Assumptions SourceDriverFrontend.exact.
Print Assumptions SourceDriverFrontend.chunks.
