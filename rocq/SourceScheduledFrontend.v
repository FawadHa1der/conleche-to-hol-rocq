(** Actual Fast input and pinned prelude feed both fully computed logical
    checking phases. No worker observations or parsed declarations are
    supplied to the complete chunks entry point. *)
From ConLeche Require Import Syntax Frontend ExportLocated ExportFastDriver ExportRoundsGlobal ExportOwnerStreamInput
 CoreKnot SourceScheduledPool SourceParallelPool SourceRecordInstall SourcePreparation SourcePreludeParse
 SourceFastFrontend SourceOwnerFrontend SourceOwnerInput.
Unset Implicit Arguments.
Module SourceScheduledFrontend.
Local Opaque CoreKnot.checkFuel SourcePreludeParse.declarations ExportFastDriver.parseChunks.
Inductive Failure:=ParseFailure(reason:ExportLocated.Failure)|ParallelFailure(reason:SourceParallelPool.Failure).
Definition checkResult(r:SourceParallelPool.Failure+Env):Failure+Env:=match r with
 |inl err=>inl(ParallelFailure err)|inr out=>inr out end.
Definition executedPrepared mode pins ds missing hash parts jobs:=
 SourceScheduledPool.executed mode CoreKnot.checkFuel pins missing(SourcePreparation.prepare SourcePreludeParse.declarations ds)
 hash parts jobs.
Definition executed mode pins(parsed:ExportLocated.Result(list Declaration))missing hash parts jobs:Failure+Env:=
 match parsed with inl err=>inl(ParseFailure err)|inr ds=>checkResult(executedPrepared mode pins ds missing hash parts jobs)end.
Theorem accepted mode pins parsed missing hash parts jobs out:0<parts->
 executed mode pins parsed missing hash parts jobs=inr out->SourceOwnerFrontend.run mode pins parsed=inr out.
Proof.
 intro Parts;destruct parsed as[err|ds];[discriminate|].
 cbn[executed];unfold checkResult;destruct(executedPrepared mode pins ds missing hash parts jobs)as[err|next]eqn:Checked;[discriminate|].
 intro Accepted;injection Accepted;intro;subst next.
 pose proof(SourceScheduledPool.accepted mode CoreKnot.checkFuel pins missing _ hash parts jobs out Parts Checked)as Fold.
 change(SourceFastFrontend.prepared mode pins SourcePreludeParse.declarations ds=inr out)in Fold.
 change(SourceFastFrontend.checkResult(SourceFastFrontend.prepared mode pins SourcePreludeParse.declarations ds)=inr out).
 rewrite Fold;reflexivity.
Qed.
Theorem input defaults mode pins bs original parsed missing hash parts jobs out:0<parts->
 ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs original parsed->
 executed mode pins parsed missing hash parts jobs=inr out->SourceFastFrontend.run mode pins original=inr out.
Proof.
 intros Parts Run Accepted;apply SourceOwnerInput.accepted with(defaults:=defaults)(bs:=bs)(parsed:=parsed);[exact Run|].
 exact(accepted mode pins parsed missing hash parts jobs out Parts Accepted).
Qed.
Definition run mode pins chunks missing hash parts jobs:=executed mode pins
 (SourceFastFrontend.declarationsOf(ExportFastDriver.parseChunks chunks))missing hash parts jobs.
Theorem chunks mode pins original missing hash parts jobs out:0<parts->
 run mode pins original missing hash parts jobs=inr out->SourceFastFrontend.run mode pins original=inr out.
Proof.
 intros Parts Accepted;unfold run in Accepted.
 pose proof(accepted mode pins _ missing hash parts jobs out Parts Accepted)as Owned.
 unfold SourceFastFrontend.run;rewrite SourceFastFrontend.builtin_parsed;cbn[SourceFastFrontend.preludeResult].
 destruct(ExportFastDriver.parseChunks original)as[err|st];[discriminate|exact Owned].
Qed.
End SourceScheduledFrontend.
Print Assumptions SourceScheduledFrontend.input.
Print Assumptions SourceScheduledFrontend.chunks.
