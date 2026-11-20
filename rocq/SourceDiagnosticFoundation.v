(** The fully constructed diagnostic checker reaches the existing primitive
    foundation, including unrestricted general inductives and quotients.
    Primitive laws and metatheory remain explicit theorem parameters. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 SourceFoundation SourceStoredFoundation SourceSignedFoundation SourceCapableFoundation SourceCompleteCached
 SourceDiagnosticComplete SourceIndex CachedExecutable CachedSound.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticFoundation.
Local Opaque SourceDiagnosticComplete.declarations.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted ds out:SourceDiagnosticComplete.declarations mode pins ds=inr out->
 exists model:EnvModel out,inhabited(SourceCapableFoundation.State C M H out model).
Proof.
 intro Checked;apply SourceDiagnosticComplete.acceptance in Checked.
 exact(SourceCompleteCached.declarations C M H mode pins verified OccChoice TupleExt TreeMeta ds out Checked).
Qed.
Theorem model_exists ds out:SourceDiagnosticComplete.declarations mode pins ds=inr out->inhabited(Model out).
Proof. intro Checked;destruct(accepted ds out Checked)as[model state];constructor;exact(Model_of_EnvModel model). Qed.
Theorem no_false_constant ds out ci:SourceDiagnosticComplete.declarations mode pins ds=inr out->
 In ci(env_consts out)->cv_type(toConstantVal ci)=EConst falseName[]->False.
Proof.
 intros Checked Inside TypeClaim;destruct(accepted ds out Checked)as[model state].
 destruct(@em_mem V ST out model ci Inside(fun _=>0)(fun _=>empty))as[denoted member].
 rewrite TypeClaim in denoted,member;cbn[WellDenoted interp]in denoted,member.
 destruct denoted as[fc[found levels]];rewrite found in member;rewrite(@em_false_empty V ST out model fc _ found)in member.
 exact(not_mem_empty member).
Qed.
Theorem checker ds out:SourceDiagnosticComplete.declarations mode pins ds=inr out->
 exists model:EnvModel out,forall phi mode' fuel,verifiedChecks mode'=true->
 CachedSound.Sound out model phi mode'(CachedExecutable.knot mode'(SourceIndex.make out)fuel).
Proof.
 intro Checked;destruct(accepted ds out Checked)as[model[state]].
 exists model;apply(SourceFoundation.cached C M H out model).
 exact(SourceStoredFoundation.foundation C M H out model
 (SourceSignedFoundation.stored C M H out model(SourceCapableFoundation.signed C M H out model state))).
Qed.
End Foundation.
End SourceDiagnosticFoundation.
Print Assumptions SourceDiagnosticFoundation.accepted.
Print Assumptions SourceDiagnosticFoundation.no_false_constant.
Print Assumptions SourceDiagnosticFoundation.checker.
