(** Exact owner input and pinned prelude feed fully constructed logical
    parallel installation and actual finite pooled checks. *)
From ConLeche Require Import Syntax Frontend ExportLocated ExportRoundsGlobal ExportOwnerStreamInput
 CoreKnot SourceConstructedPool SourceParallelPool SourceRecordInstall SourcePreparation SourcePreludeParse
 SourceFastFrontend SourceOwnerFrontend SourceOwnerInput.
Unset Implicit Arguments.
Module SourceConstructedFrontend.
Local Opaque CoreKnot.checkFuel SourcePreludeParse.declarations.
Inductive Failure:=ParseFailure(reason:ExportLocated.Failure)|ParallelFailure(reason:SourceParallelPool.Failure).
Definition checkResult(r:SourceParallelPool.Failure+Env):Failure+Env:=match r with
 |inl err=>inl(ParallelFailure err)|inr out=>inr out end.
Definition executedPrepared mode pins ds missing hash parts streams:=
 SourceConstructedPool.executed mode CoreKnot.checkFuel pins missing(SourcePreparation.prepare SourcePreludeParse.declarations ds)
 hash parts streams.
Definition executed mode pins(parsed:ExportLocated.Result(list Declaration))missing hash parts streams:
 option(Failure+Env):=match parsed with
 |inl err=>Some(inl(ParseFailure err))
 |inr ds=>option_map checkResult(executedPrepared mode pins ds missing hash parts streams)end.
Theorem accepted mode pins parsed missing hash parts streams out:0<parts->
 executed mode pins parsed missing hash parts streams=Some(inr out)->
 SourceOwnerFrontend.run mode pins parsed=inr out.
Proof.
 intro Parts;destruct parsed as[err|ds];[discriminate|].
 cbn[executed];destruct(executedPrepared mode pins ds missing hash parts streams)as[[err|next]|]eqn:Checked;try discriminate.
 intro Accepted;injection Accepted;intro;subst next.
 pose proof(SourceConstructedPool.accepted mode CoreKnot.checkFuel pins missing _ hash parts streams out Parts Checked)as Fold.
 change(SourceFastFrontend.prepared mode pins SourcePreludeParse.declarations ds=inr out)in Fold.
 change(SourceFastFrontend.checkResult(SourceFastFrontend.prepared mode pins SourcePreludeParse.declarations ds)=inr out).
 rewrite Fold;reflexivity.
Qed.
Theorem input defaults mode pins bs original parsed missing hash parts streams out:0<parts->
 ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs original parsed->
 executed mode pins parsed missing hash parts streams=Some(inr out)->
 SourceFastFrontend.run mode pins original=inr out.
Proof.
 intros Parts Run Accepted;apply SourceOwnerInput.accepted with(defaults:=defaults)(bs:=bs)(parsed:=parsed);[exact Run|].
 apply(accepted mode pins parsed missing hash parts streams out Parts);exact Accepted.
Qed.
End SourceConstructedFrontend.
Print Assumptions SourceConstructedFrontend.input.
