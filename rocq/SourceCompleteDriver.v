(** Original-input model and checker theorems with the actual jobs-based
    serial/pool checking lane and computed prediction partition count.
    Native IO/runtime/CLI effects remain a separate execution boundary. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend Frontend
 SourceDriverFrontend SourceCompleteFast HoleAcc NatWfChecks SourceIndex CachedExecutable CachedSound.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCompleteDriver.
Local Opaque SourceDriverFrontend.run.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem model_exists input missing hash jobs out:
 SourceDriverFrontend.run mode pins input missing hash jobs=Some(inr out)->inhabited(Model out).
Proof.
 intro Accepted;pose proof(SourceDriverFrontend.chunks mode pins input missing hash jobs out Accepted)as Checked.
 exact(SourceCompleteFast.model_exists C M H mode pins verified OccChoice TupleExt TreeMeta input out Checked).
Qed.
Theorem no_false_constant input missing hash jobs out ci:
 SourceDriverFrontend.run mode pins input missing hash jobs=Some(inr out)->
 In ci(env_consts out)->cv_type(toConstantVal ci)=EConst falseName[]->False.
Proof.
 intro Accepted;pose proof(SourceDriverFrontend.chunks mode pins input missing hash jobs out Accepted)as Checked.
 apply(SourceCompleteFast.no_false_constant C M H mode pins verified OccChoice TupleExt TreeMeta input out ci Checked).
Qed.
Theorem checker input missing hash jobs out:
 SourceDriverFrontend.run mode pins input missing hash jobs=Some(inr out)->exists model:EnvModel out,
 forall phi mode' fuel,verifiedChecks mode'=true->
 CachedSound.Sound out model phi mode'(CachedExecutable.knot mode'(SourceIndex.make out)fuel).
Proof.
 intro Accepted;pose proof(SourceDriverFrontend.chunks mode pins input missing hash jobs out Accepted)as Checked.
 exact(SourceCompleteFast.checker C M H mode pins verified OccChoice TupleExt TreeMeta input out Checked).
Qed.
End Foundation.
End SourceCompleteDriver.
Print Assumptions SourceCompleteDriver.model_exists.
Print Assumptions SourceCompleteDriver.no_false_constant.
Print Assumptions SourceCompleteDriver.checker.
