(** Pinned-prelude preparation, the actual serial installer and a source-style
    proof-carrying pooled check result feed the constructed checker endpoint. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportLocated ExportRoundsGlobal ExportOwnerStreamInput
 CoreKnot CachedImmediate CachedBlockTail CachedPoolDriver SourcePreparation SourcePreludeParse SourceFastFrontend SourceOwnerFrontend SourceOwnerInput.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePooledFrontend.
Local Opaque CoreKnot.checkFuel SourcePreludeParse.declarations.
Definition prepared mode pins ds replies:=CachedPoolDriver.run
 (CachedImmediate.step mode CoreKnot.checkFuel pins(CachedBlockTail.checkBlock mode CoreKnot.checkFuel))mode
 (SourcePreparation.prepare SourcePreludeParse.declarations ds)replies.
Definition run mode pins(parsed:ExportLocated.Result(list Declaration))replies:SourceFastFrontend.Failure+Env:=match parsed with
 |inl err=>inl(SourceFastFrontend.ParseFailure err)|inr ds=>SourceFastFrontend.checkResult(prepared mode pins ds replies)end.
Theorem accepted mode pins parsed replies out:run mode pins parsed replies=inr out->SourceOwnerFrontend.run mode pins parsed=inr out.
Proof.
 destruct parsed as[err|ds];[discriminate|].
 change(SourceFastFrontend.checkResult(prepared mode pins ds replies)=inr out->
 SourceFastFrontend.checkResult(SourceFastFrontend.prepared mode pins SourcePreludeParse.declarations ds)=inr out).
 unfold SourceFastFrontend.checkResult;destruct(prepared mode pins ds replies)as[err|next]eqn:Checked;[discriminate|].
 intro Accepted;injection Accepted as Equal;subst next.
 pose proof(CachedPoolDriver.accepted _ _ _ _ _ Checked)as Fold.
 change(SourceFastFrontend.prepared mode pins SourcePreludeParse.declarations ds=inr out)in Fold;rewrite Fold;reflexivity.
Qed.
Theorem accepted_input defaults mode pins bs input parsed replies out:
 ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs input parsed->
 run mode pins parsed replies=inr out->SourceFastFrontend.run mode pins input=inr out.
Proof.
 intros Run Accepted;apply SourceOwnerInput.accepted with(defaults:=defaults)(bs:=bs)(parsed:=parsed);[exact Run|].
 exact(accepted mode pins parsed replies out Accepted).
Qed.
Definition executedPrepared mode pins ds streams:=CachedPoolDriver.executed
 (CachedImmediate.step mode CoreKnot.checkFuel pins(CachedBlockTail.checkBlock mode CoreKnot.checkFuel))mode
 (SourcePreparation.prepare SourcePreludeParse.declarations ds)streams.
Definition executed mode pins(parsed:ExportLocated.Result(list Declaration))streams:option(SourceFastFrontend.Failure+Env):=match parsed with
 |inl err=>Some(inl(SourceFastFrontend.ParseFailure err))
 |inr ds=>option_map SourceFastFrontend.checkResult(executedPrepared mode pins ds streams)end.
Theorem executed_accepted mode pins parsed streams out:executed mode pins parsed streams=Some(inr out)->
 SourceOwnerFrontend.run mode pins parsed=inr out.
Proof.
 destruct parsed as[err|ds];[discriminate|].
 cbn[executed];destruct(executedPrepared mode pins ds streams)as[[err|next]|]eqn:Checked;try discriminate.
 intro Accepted;injection Accepted as Equal;subst next.
 pose proof(CachedPoolDriver.executed_accepted _ _ _ _ _ Checked)as Fold.
 change(SourceFastFrontend.prepared mode pins SourcePreludeParse.declarations ds=inr out)in Fold.
 change(SourceFastFrontend.checkResult(SourceFastFrontend.prepared mode pins SourcePreludeParse.declarations ds)=inr out).
 rewrite Fold;reflexivity.
Qed.
Theorem executed_input defaults mode pins bs input parsed streams out:
 ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs input parsed->
 executed mode pins parsed streams=Some(inr out)->SourceFastFrontend.run mode pins input=inr out.
Proof.
 intros Run Accepted;apply SourceOwnerInput.accepted with(defaults:=defaults)(bs:=bs)(parsed:=parsed);[exact Run|].
 exact(executed_accepted mode pins parsed streams out Accepted).
Qed.
End SourcePooledFrontend.
Print Assumptions SourcePooledFrontend.accepted_input.
Print Assumptions SourcePooledFrontend.executed_input.
