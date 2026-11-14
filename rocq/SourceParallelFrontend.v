(** Exact owner input, pinned prelude, computed all-record parallel
    installs and actual pooled checks enter the same constructed checker. *)
From ConLeche Require Import Syntax Frontend ExportLocated ExportRoundsGlobal ExportOwnerStreamInput
 CoreKnot SourceBaseInsert SourceBaseBuilder SourceParallelPool SourceRecordInstall SourcePreparation SourcePreludeParse
 SourceFastFrontend SourceOwnerFrontend SourceOwnerInput.
Unset Implicit Arguments.
Module SourceParallelFrontend.
Local Opaque CoreKnot.checkFuel SourcePreludeParse.declarations.
Inductive Failure:=ParseFailure(reason:ExportLocated.Failure)|ParallelFailure(reason:SourceParallelPool.Failure).
Definition checkResult(r:SourceParallelPool.Failure+Env):Failure+Env:=match r with
 |inl err=>inl(ParallelFailure err)|inr out=>inr out end.
Definition executedPrepared mode pins ds missing hash B slots vis replies streams:=
 SourceParallelPool.executed mode CoreKnot.checkFuel pins missing(SourcePreparation.prepare SourcePreludeParse.declarations ds)
 hash B slots vis replies streams.
Definition executed mode pins(parsed:ExportLocated.Result(list Declaration))missing hash B slots vis replies streams:
 option(Failure+Env):=match parsed with
 |inl err=>Some(inl(ParseFailure err))
 |inr ds=>option_map checkResult(executedPrepared mode pins ds missing hash B slots vis replies streams)end.
Section Built.
Variables(predicted:SourceBaseInsert.PredictedSlots)(offs:list nat)(buckets:list(list(list nat))).
Variable shards:list(SourceBaseBuilder.BuiltShard predicted offs buckets).
Let B:=SourceBaseBuilder.buildBase predicted offs buckets shards.
Theorem accepted mode pins parsed missing hash slots vis replies streams out:
 executed mode pins parsed missing hash B slots vis replies streams=Some(inr out)->
 SourceOwnerFrontend.run mode pins parsed=inr out.
Proof.
 destruct parsed as[err|ds];[discriminate|].
 cbn[executed];destruct(executedPrepared mode pins ds missing hash B slots vis replies streams)as[[err|next]|]eqn:Checked;try discriminate.
 intro Accepted;injection Accepted;intro;subst next.
 pose proof(SourceParallelPool.accepted mode CoreKnot.checkFuel pins missing _ hash B slots vis replies streams out
   (SourceBaseBuilder.built_base_injective hash predicted offs buckets shards)Checked)as Fold.
 change(SourceFastFrontend.prepared mode pins SourcePreludeParse.declarations ds=inr out)in Fold.
 change(SourceFastFrontend.checkResult(SourceFastFrontend.prepared mode pins SourcePreludeParse.declarations ds)=inr out).
 rewrite Fold;reflexivity.
Qed.
Theorem input defaults mode pins bs original parsed missing hash slots vis replies streams out:
 ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs original parsed->
 executed mode pins parsed missing hash B slots vis replies streams=Some(inr out)->
 SourceFastFrontend.run mode pins original=inr out.
Proof.
 intros Run Accepted;apply SourceOwnerInput.accepted with(defaults:=defaults)(bs:=bs)(parsed:=parsed);[exact Run|].
 apply(accepted mode pins parsed missing hash slots vis replies streams out);exact Accepted.
Qed.
End Built.
End SourceParallelFrontend.
Print Assumptions SourceParallelFrontend.input.
