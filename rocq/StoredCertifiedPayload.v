(** Actual certified raw constructor arguments recover the canonical stored
    field fit and exact parameters, including proof-valued parameters. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockHoleFacts FormerCheckFacts ConstructorGroupFacts OpenTyping OpenSyntaxFacts
  HoleMono SpineModel StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredFormerLevels
  StoredConstructorReading StoredConstructorRawFields SourceModelContext SourceModelExtension
  FittedSpine FittedParameterEquality SourceTelescopeExtension ContainerCtorLookup.
From ConLeche Require Import SourceTelescopeFrames SourceFrame SourceConstants SourceLevelSupport CertifiedTelescopeFields SourceComparisonValues.
Import ListNotations.
Unset Implicit Arguments.
Module StoredCertifiedPayload.
Import BlockInstallation BlockPositivity.
Section Slots.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis levels:StoredFormerLevels.Holds env cval datum.
Hypothesis names:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Theorem fields:forall c j cv np nf,StoredConstructorReading.Entry C M H datum env c j cv np nf->
  forall psi base ps args fs rho rest,length ps=np->length args=np->length fs=nf->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  SpineModel.TeleFit cval env psi rho(cv_type cv)(args++fs)rest->
  Forall2 SourceComparisonValues.WeakEq args ps->
  args=ps /\
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base)))
    (StoredLfpDatum.fields datum psi c j)fs /\
  exists params body raw leaf,
    InductiveBlocks.stripPis np(cv_type cv)=Some(params,body) /\
    InductiveBlocks.stripPis nf body=Some(raw,leaf) /\
    rest=interp cval env psi(HoleMonotonicity.consList fs(HoleMonotonicity.consList ps base))leaf.
Proof.
  intros c j cv np nf entry psi base ps args fs rho rest count argsCount fieldCount satisfied certified compared.
  destruct(StoredConstructorRawFields.checked C M H env cval datum clause signature syntax levels names
    c j cv np nf entry psi base ps count satisfied)as[params[body[raw[leaf[paramStrip[fieldStrip reading]]]]]].
  assert(parameterSat:Sat cval env psi(rev params)(HoleMonotonicity.consList ps base)).
  { apply(SourceModelContext.satisfied _ _ _ _(StoredFormerSyntax.frozen env cval datum syntax)).
    pose proof(StoredConstructorReading.parameters C M H datum env c j cv np nf entry psi _ satisfied)as sat.
    unfold FormerCheckFacts.parameters in sat.
    rewrite(ConstructorGroupFacts.stripPis_piBinders _ _ _ _ paramStrip)in sat.
    rewrite <-(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ paramStrip)),firstn_app,firstn_all,Nat.sub_diag in sat.
    cbn[firstn]in sat;rewrite app_nil_r in sat;exact sat. }
  assert(parameterFit:HoleMonotonicity.SpineFit cval env psi base params ps).
  { apply FittedSpine.fixed;[rewrite(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ paramStrip));exact count|exact parameterSat]. }
  assert(bound:bvarBound(cv_type cv)=0).
  { pose proof(proj1(SourceFrame.bounded_spec _ 0)(StoredConstructorReading.bounded C M H datum env c j cv np nf entry));lia. }
  pose proof(proj1(SourceTelescopeFrames.closed cval env psi(cv_type cv)bound(args++fs)rho base rest)certified)as baseFit.
  destruct(CertifiedTelescopeFields.split cval env psi np(cv_type cv)params body paramStrip args fs base rest argsCount baseFit)
    as[argumentFit tailFit].
  assert(closed:SourceConstants.ClosedWithParams(cv_lparams cv)(cv_type cv)).
  { split;[exact(StoredConstructorReading.declared C M H datum env c j cv np nf entry)|split;
      [exact(StoredConstructorReading.closed C M H datum env c j cv np nf entry)|exact bound]]. }
  pose proof(StoredConstructorReading.lookup C M H datum env c j cv np nf entry)as lookup.
  pose proof(proj1(SourceLevelSupport.raw_type env model _ _ lookup closed psi base))as denoted.
  assert(equal:args=ps).
  { exact(FittedParameterEquality.arguments cval env psi np(cv_type cv)params body base args ps
      paramStrip denoted argumentFit parameterFit compared). }
  subst args;destruct(CertifiedTelescopeFields.fields cval env psi nf body raw leaf fieldStrip fs
    (HoleMonotonicity.consList ps base)rest fieldCount tailFit)as[rawFit result].
  split;[reflexivity|split;[apply reading;exact rawFit|]].
  exists params,body,raw,leaf;repeat split;assumption.
Qed.
End Slots.
End StoredCertifiedPayload.
Print Assumptions StoredCertifiedPayload.fields.
