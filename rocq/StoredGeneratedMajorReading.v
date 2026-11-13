(** A generated major reads the selected stored carrier at the preserving
    universe assignment. Parameter fit is recovered from satisfaction at
    the actual evaluated parameter frame, not supplied as a new oracle. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono SpineModel TupleTower
  StoredLfpDatum StoredFormerLevels SourceLevelInstance GeneratedMajorReading FittedSpine.
Import ListNotations.
Unset Implicit Arguments.
Module StoredGeneratedMajorReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis levels:StoredFormerLevels.Holds env cval datum.
Hypothesis congruent:forall name phi psi,(forall n,phi n=psi n)->cval name phi=cval name psi.
Variables(m:nat)(cv:ConstantVal)(caps:IndCaps)(g:ClassGen)(c dep:nat)(fvs:list Expr)(major:Expr)(phi:Name->nat).
Local Abbreviation target:=(nth c(genClasses g)defaultMajor).
Local Abbreviation psi:=(UniverseCompare.substFn phi(cv_lparams cv)(majorLevels target)).
Hypothesis member:m<StoredLfpDatum.members datum.
Hypothesis found:Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps).
Hypothesis name:majorInd target=StoredLfpDatum.member datum m.
Hypothesis arity:length(majorLevels target)=length(cv_lparams cv).
Hypothesis opened:genMajor g c dep=Some(fvs,major).
Hypothesis parameter_count:length(majorArgs target)=length(StoredLfpDatum.params datum psi).
Hypothesis scopes:forall a,In a(majorArgs target)->Scoped dep a.
Theorem named:forall rho,
  interp cval env phi rho(GeneratedMajorReading.namedFormer g c)=cval(StoredLfpDatum.member datum m)psi.
Proof.
  intro rho;unfold GeneratedMajorReading.namedFormer;rewrite name;cbn[interp];rewrite found;cbn[toConstantVal].
  etransitivity;[apply congruent;exact(SourceLevelInstance.restricted _ _ _ arity)|].
  exact(StoredFormerLevels.named env cval datum levels m cv caps member found psi).
Qed.
Theorem reading:forall rho base ys,
  StoredLfpDatum.ParameterSat C M H datum psi
    (HoleMonotonicity.consList(GeneratedMajorReading.parameterValues C M H cval env phi g c dep rho)base)->
  length ys=length fvs->
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (HoleMonotonicity.consList(GeneratedMajorReading.parameterValues C M H cval env phi g c dep rho)base)
    (StoredLfpDatum.indexFields datum m psi)ys->
  interp cval env phi(HoleMonotonicity.consList ys rho)(readAt(dep+length fvs)major)=
  P.app C M(StoredLfpDatum.carrier C M H datum psi
    (HoleMonotonicity.consList(GeneratedMajorReading.parameterValues C M H cval env phi g c dep rho)base)m)
    (TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)ys).
Proof.
  intros rho base ys sat count fit;unfold ST.
  rewrite(GeneratedMajorReading.major_app C M H cval env phi g c dep fvs major opened scopes rho ys count),named.
  apply(StoredLfpDatum.leaf C M H datum cval clause m member psi base);[|exact fit].
  apply FittedSpine.fixed;[unfold GeneratedMajorReading.parameterValues;rewrite length_map;exact parameter_count|exact sat].
Qed.
End Reading.
End StoredGeneratedMajorReading.
Print Assumptions StoredGeneratedMajorReading.reading.
