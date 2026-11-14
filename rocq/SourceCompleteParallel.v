(** Constructed foundation and cached-checker soundness after exact owner
    input, constructed base shards, the all-record finite parallel commit
    loop and actual finite pooled checking. Native scheduling/publication
    provenance remains the explicit operational refinement boundary. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend Frontend
 ExportLocated ExportRoundsGlobal ExportOwnerStreamInput SourceBaseInsert SourceBaseBuilder
 SourceParallelFrontend SourceCompleteFast HoleAcc NatWfChecks SourceIndex CachedExecutable CachedSound.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCompleteParallel.
Local Opaque SourceParallelFrontend.executed ExportLocated.addressSpace.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Variables(predicted:SourceBaseInsert.PredictedSlots)(offs:list nat)(buckets:list(list(list nat))).
Variable shards:list(SourceBaseBuilder.BuiltShard predicted offs buckets).
Let B:=SourceBaseBuilder.buildBase predicted offs buckets shards.
Theorem model_exists defaults bs input parsed missing hash slots vis replies streams out:
 ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs input parsed->
 SourceParallelFrontend.executed mode pins parsed missing hash B slots vis replies streams=Some(inr out)->inhabited(Model out).
Proof.
 intros Run Accepted;pose proof(SourceParallelFrontend.input predicted offs buckets shards defaults mode pins bs input parsed missing hash slots vis replies streams out Run Accepted)as Checked.
 exact(SourceCompleteFast.model_exists C M H mode pins verified OccChoice TupleExt TreeMeta input out Checked).
Qed.
Theorem no_false_constant defaults bs input parsed missing hash slots vis replies streams out ci:
 ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs input parsed->
 SourceParallelFrontend.executed mode pins parsed missing hash B slots vis replies streams=Some(inr out)->
 In ci(env_consts out)->cv_type(toConstantVal ci)=EConst falseName[]->False.
Proof.
 intros Run Accepted;pose proof(SourceParallelFrontend.input predicted offs buckets shards defaults mode pins bs input parsed missing hash slots vis replies streams out Run Accepted)as Checked.
 apply(SourceCompleteFast.no_false_constant C M H mode pins verified OccChoice TupleExt TreeMeta input out ci Checked).
Qed.
Theorem checker defaults bs input parsed missing hash slots vis replies streams out:
 ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs input parsed->
 SourceParallelFrontend.executed mode pins parsed missing hash B slots vis replies streams=Some(inr out)->exists model:EnvModel out,
 forall phi mode' fuel,verifiedChecks mode'=true->
 CachedSound.Sound out model phi mode'(CachedExecutable.knot mode'(SourceIndex.make out)fuel).
Proof.
 intros Run Accepted;pose proof(SourceParallelFrontend.input predicted offs buckets shards defaults mode pins bs input parsed missing hash slots vis replies streams out Run Accepted)as Checked.
 exact(SourceCompleteFast.checker C M H mode pins verified OccChoice TupleExt TreeMeta input out Checked).
Qed.
End Foundation.
End SourceCompleteParallel.
Print Assumptions SourceCompleteParallel.model_exists.
Print Assumptions SourceCompleteParallel.no_false_constant.
Print Assumptions SourceCompleteParallel.checker.
