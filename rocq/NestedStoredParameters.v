(** Actual accepted block parameters supply the common stored context,
    all member contexts and explicit fitted spines before recursors exist.
    The context is kept in the same frozen former model as the operator. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot SourceClaims
  FormerCheckFacts AcceptedMotiveRange NestedConstructorConstruction FormerLookupFacts UnitlikeIndexShape
  NestedPassFacts SourceInstalledInvariant SourceInstalledResolution SourceServices
  AcceptedParameterCoherence AcceptedParameterContexts SatisfiedSpine HoleMono.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredParameters.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Parameters.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)
  (decl:list ConstantInfo)(rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:NestedConstructorConstruction.Result C M H env old mode fuel decl rawp q out.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl rawp q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl rawp q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl rawp q out result).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation own:=(AcceptedMotiveRange.parameters cvs ctx).
Definition common:=own 0.
Definition Satisfied psi rho:=Sat cval env1 psi(rev common)rho.
Local Definition facts:=NestedConstructorConstruction.source C M H env old mode fuel decl rawp q out result.
Local Definition block_run:=NestedPassFacts.formers _ _ _ _ _ _ _ facts.
Local Definition context_run:=NestedPassFacts.context _ _ _ _ _ _ _ facts.
Local Definition growth:=NestedConstructorConstruction.first_growth C M H env old mode fuel decl rawp q out result.
Lemma first_member:nth_error cvs 0=Some(nth 0 cvs InductiveBlocks.defaultCV).
Proof.
  pose proof context_run as run;unfold blockNestCtx in run.
  destruct(passFormers q);[discriminate|reflexivity].
Qed.
Lemma names:map cv_name cvs=ctxNames ctx.
Proof. exact(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run). Qed.
Lemma parameter_length:forall m,m<length(ctxNames ctx)->length(own m)=ctxNumParams ctx.
Proof. exact(UnitlikeIndexShape.parameters_length ops env env1 rawp p isRec cvs ctx holes block_run context_run). Qed.
Lemma length_common:length common=ctxNumParams ctx.
Proof.
  apply parameter_length;rewrite <-names,length_map.
  apply nth_error_Some;rewrite first_member;discriminate.
Qed.
Hypothesis installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis verified:verifiedChecks mode=true.
Local Definition calls psi:=SourceInstalledInvariant.core C M H env old installed psi fuel mode verified.
Local Definition defeq psi:=SourceServices.defeq env old(CoreKnot.pureKnot mode fuel)calls psi.
Local Definition types psi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls cv hc psi rho.
Theorem fitted:forall psi base values,HoleMonotonicity.SpineFit cval env1 psi base common values->
  forall m cv,nth_error cvs m=Some cv->
    HoleMonotonicity.SpineFit cval env1 psi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values.
Proof.
  intros psi base values fit m cv member.
  exact(proj1(AcceptedParameterCoherence.fit C M H env env1 old first psi ops rawp p isRec cvs ctx holes
    block_run context_run growth(defeq psi)(types psi)0 _ first_member m cv member base values)fit).
Qed.
Theorem contexts:forall m,m<length(ctxNames ctx)->forall psi rho,
  Satisfied psi rho<->Sat cval env1 psi(rev(own m))rho.
Proof.
  intros m hm psi rho.
  assert(member:nth_error cvs m=Some(nth m cvs InductiveBlocks.defaultCV)).
  { apply nth_error_nth';rewrite <-names,length_map in hm;exact hm. }
  exact(AcceptedParameterContexts.contexts C M H env env1 old first psi ops rawp p isRec cvs ctx holes
    block_run context_run growth(defeq psi)(types psi)0 _ first_member m _ member rho).
Qed.
Theorem reconstruct:forall psi rho,Satisfied psi rho->exists values base,
  length values=ctxNumParams ctx /\(forall i,HoleMonotonicity.consList values base i=rho i) /\
  forall m cv,nth_error cvs m=Some cv->
    HoleMonotonicity.SpineFit cval env1 psi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)values.
Proof.
  intros psi rho sat;destruct(SatisfiedSpine.telescope cval env1 psi common rho sat)as[values[base[fit[len equal]]]].
  exists values,base;split;[rewrite len;exact length_common|split;[exact equal|exact(fitted psi base values fit)]].
Qed.
End Parameters.
End NestedStoredParameters.
Print Assumptions NestedStoredParameters.reconstruct.
