(** Owner ParseOutcome declarations enter the same pinned-prelude preparation
    and concrete memoized checker as the ordinary byte frontend. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportLocated ExportFastDriver ExportStreamEquiv ExportRoundsGlobal ExportOwnerStream
 SourceFastFrontend SourcePreludeParse.
Import ListNotations.
Unset Implicit Arguments.
Module SourceOwnerFrontend.
Local Opaque ExportLocated.addressSpace ExportFastDriver.parseChunks SourcePreludeParse.declarations.
Definition run mode pins(parsed:ExportLocated.Result(list Declaration)):SourceFastFrontend.Failure+Env:=match parsed with
 |inl err=>inl(SourceFastFrontend.ParseFailure err)
 |inr ds=>SourceFastFrontend.checkResult(SourceFastFrontend.prepared mode pins SourcePreludeParse.declarations ds)end.
Theorem observation mode pins parsed:run mode pins(ExportStreamEquiv.observe parsed)=
 SourceFastFrontend.parseResult mode pins SourcePreludeParse.declarations parsed.
Proof. destruct parsed;reflexivity. Qed.
Theorem refines mode pins chunks parsed:ExportStreamEquiv.observe(ExportFastDriver.parseChunks chunks)=parsed->
 run mode pins parsed=SourceFastFrontend.run mode pins chunks.
Proof.
 intro Parsed;unfold SourceFastFrontend.run;rewrite SourceFastFrontend.builtin_parsed.
 cbn[SourceFastFrontend.preludeResult];rewrite<-Parsed;apply observation.
Qed.
Theorem accepted defaults mode pins bs parsed out:
 ExportOwnerStream.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs parsed->
 run mode pins parsed=inr out->exists chunks,SourceFastFrontend.run mode pins chunks=inr out.
Proof.
 intros Run Accepted;destruct(ExportOwnerStream.initial defaults ExportLocated.addressSpace bs parsed Run)as[chunks Parsed].
 change(ExportStreamEquiv.observe(ExportFastDriver.parseChunks chunks)=parsed)in Parsed.
 exists chunks;rewrite<-(refines mode pins chunks parsed Parsed);exact Accepted.
Qed.
End SourceOwnerFrontend.
Print Assumptions SourceOwnerFrontend.accepted.
