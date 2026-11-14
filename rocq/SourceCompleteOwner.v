(** Constructed foundation and cached-checker soundness following a finite
    normal-return owner stream execution through actual coordinator controls. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend Frontend
 ExportLocated ExportRoundsGlobal ExportOwnerStream SourceOwnerFrontend SourceCompleteFast HoleAcc NatWfChecks SourceIndex CachedExecutable CachedSound.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCompleteOwner.
Local Opaque SourceOwnerFrontend.run ExportLocated.addressSpace.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem model_exists defaults bs parsed out:
 ExportOwnerStream.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs parsed->
 SourceOwnerFrontend.run mode pins parsed=inr out->inhabited(Model out).
Proof.
 intros Run Accepted;destruct(SourceOwnerFrontend.accepted defaults mode pins bs parsed out Run Accepted)as[chunks Checked].
 exact(SourceCompleteFast.model_exists C M H mode pins verified OccChoice TupleExt TreeMeta chunks out Checked).
Qed.
Theorem no_false_constant defaults bs parsed out ci:
 ExportOwnerStream.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs parsed->
 SourceOwnerFrontend.run mode pins parsed=inr out->In ci(env_consts out)->cv_type(toConstantVal ci)=EConst falseName[]->False.
Proof.
 intros Run Accepted;destruct(SourceOwnerFrontend.accepted defaults mode pins bs parsed out Run Accepted)as[chunks Checked].
 apply(SourceCompleteFast.no_false_constant C M H mode pins verified OccChoice TupleExt TreeMeta chunks out ci Checked).
Qed.
Theorem checker defaults bs parsed out:
 ExportOwnerStream.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs parsed->
 SourceOwnerFrontend.run mode pins parsed=inr out->exists model:EnvModel out,
 forall phi mode' fuel,verifiedChecks mode'=true->
 CachedSound.Sound out model phi mode'(CachedExecutable.knot mode'(SourceIndex.make out)fuel).
Proof.
 intros Run Accepted;destruct(SourceOwnerFrontend.accepted defaults mode pins bs parsed out Run Accepted)as[chunks Checked].
 exact(SourceCompleteFast.checker C M H mode pins verified OccChoice TupleExt TreeMeta chunks out Checked).
Qed.
End Foundation.
End SourceCompleteOwner.
Print Assumptions SourceCompleteOwner.model_exists.
Print Assumptions SourceCompleteOwner.no_false_constant.
Print Assumptions SourceCompleteOwner.checker.
