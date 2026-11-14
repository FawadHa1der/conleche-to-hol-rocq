(** Constructed foundation and cached-checker soundness following a finite
    normal-return owner stream and actual finite pooled checking execution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend Frontend
 ExportLocated ExportRoundsGlobal ExportOwnerStreamInput SourcePooledFrontend SourceCompleteFast HoleAcc NatWfChecks SourceIndex CachedExecutable CachedSound.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCompletePooled.
Local Opaque SourcePooledFrontend.executed ExportLocated.addressSpace.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem model_exists defaults bs input parsed streams out:
 ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs input parsed->
 SourcePooledFrontend.executed mode pins parsed streams=Some(inr out)->inhabited(Model out).
Proof.
 intros Run Accepted;pose proof(SourcePooledFrontend.executed_input defaults mode pins bs input parsed streams out Run Accepted)as Checked.
 exact(SourceCompleteFast.model_exists C M H mode pins verified OccChoice TupleExt TreeMeta input out Checked).
Qed.
Theorem no_false_constant defaults bs input parsed streams out ci:
 ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs input parsed->
 SourcePooledFrontend.executed mode pins parsed streams=Some(inr out)->In ci(env_consts out)->cv_type(toConstantVal ci)=EConst falseName[]->False.
Proof.
 intros Run Accepted;pose proof(SourcePooledFrontend.executed_input defaults mode pins bs input parsed streams out Run Accepted)as Checked.
 apply(SourceCompleteFast.no_false_constant C M H mode pins verified OccChoice TupleExt TreeMeta input out ci Checked).
Qed.
Theorem checker defaults bs input parsed streams out:
 ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs input parsed->
 SourcePooledFrontend.executed mode pins parsed streams=Some(inr out)->exists model:EnvModel out,
 forall phi mode' fuel,verifiedChecks mode'=true->
 CachedSound.Sound out model phi mode'(CachedExecutable.knot mode'(SourceIndex.make out)fuel).
Proof.
 intros Run Accepted;pose proof(SourcePooledFrontend.executed_input defaults mode pins bs input parsed streams out Run Accepted)as Checked.
 exact(SourceCompleteFast.checker C M H mode pins verified OccChoice TupleExt TreeMeta input out Checked).
Qed.
End Foundation.
End SourceCompletePooled.
Print Assumptions SourceCompletePooled.model_exists.
Print Assumptions SourceCompletePooled.no_false_constant.
Print Assumptions SourceCompletePooled.checker.
