(** Constructed foundation after exact original input, pinned prelude,
    fully computed logical parallel installation and actual pooled checks.
    Phase A takes no supplied base, slots, counters, replies or worker results.
    Native concurrency and phase-B claim provenance remain explicit boundaries. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend Frontend
 ExportLocated ExportRoundsGlobal ExportOwnerStreamInput SourceConstructedFrontend SourceCompleteFast HoleAcc NatWfChecks SourceIndex CachedExecutable CachedSound.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCompleteConstructed.
Local Opaque SourceConstructedFrontend.executed ExportLocated.addressSpace.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem model_exists defaults bs input parsed missing hash parts streams out:0<parts->
 ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs input parsed->
 SourceConstructedFrontend.executed mode pins parsed missing hash parts streams=Some(inr out)->inhabited(Model out).
Proof.
 intros Parts Run Accepted;pose proof(SourceConstructedFrontend.input defaults mode pins bs input parsed missing hash parts streams out Parts Run Accepted)as Checked.
 exact(SourceCompleteFast.model_exists C M H mode pins verified OccChoice TupleExt TreeMeta input out Checked).
Qed.
Theorem no_false_constant defaults bs input parsed missing hash parts streams out ci:0<parts->
 ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs input parsed->
 SourceConstructedFrontend.executed mode pins parsed missing hash parts streams=Some(inr out)->
 In ci(env_consts out)->cv_type(toConstantVal ci)=EConst falseName[]->False.
Proof.
 intros Parts Run Accepted;pose proof(SourceConstructedFrontend.input defaults mode pins bs input parsed missing hash parts streams out Parts Run Accepted)as Checked.
 apply(SourceCompleteFast.no_false_constant C M H mode pins verified OccChoice TupleExt TreeMeta input out ci Checked).
Qed.
Theorem checker defaults bs input parsed missing hash parts streams out:0<parts->
 ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs input parsed->
 SourceConstructedFrontend.executed mode pins parsed missing hash parts streams=Some(inr out)->exists model:EnvModel out,
 forall phi mode' fuel,verifiedChecks mode'=true->
 CachedSound.Sound out model phi mode'(CachedExecutable.knot mode'(SourceIndex.make out)fuel).
Proof.
 intros Parts Run Accepted;pose proof(SourceConstructedFrontend.input defaults mode pins bs input parsed missing hash parts streams out Parts Run Accepted)as Checked.
 exact(SourceCompleteFast.checker C M H mode pins verified OccChoice TupleExt TreeMeta input out Checked).
Qed.
End Foundation.
End SourceCompleteConstructed.
Print Assumptions SourceCompleteConstructed.model_exists.
Print Assumptions SourceCompleteConstructed.no_false_constant.
Print Assumptions SourceCompleteConstructed.checker.
