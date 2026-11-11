(** A stored former's closed raw parameter telescope makes parameter
    satisfaction independent of the frame below its parameter values.
    This justifies the source keyFrame's removal of the ambient prefix;
    no equality of whole valuations or interpretations is postulated. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts
  SourceFrame FlatConstructorInstall HoleMono StoredLfpDatum StoredFormerSyntax StoredFormerSignature StoredContainerLeaf
  StoredParameterFit FittedSpine SpecializedTelescopeDomains.
Import ListNotations.
Unset Implicit Arguments.
Module StoredParameterBase.
Section Parameters.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Lemma scoped:forall m,m<StoredLfpDatum.members datum->forall psi,
  SpecializedTelescopeDomains.RawScoped 0 0(StoredLfpDatum.ownParams datum m psi).
Proof.
  intros m bound psi;destruct(StoredFormerSyntax.telescope env cval datum syntax m bound)
    as[cv[caps[found[bounded[closed[declared[resolved shape]]]]]]].
  destruct(shape psi)as[s[equal level]].
  assert(strip:InductiveBlocks.stripPis(length(StoredLfpDatum.ownParams datum m psi))(cv_type cv)=
    Some(StoredLfpDatum.ownParams datum m psi,InductiveBlocks.mkPis(StoredLfpDatum.indexFields datum m psi)(ESort s))).
  { rewrite equal,StoredContainerLeaf.mkPis_append;apply StoredContainerLeaf.strip_prefix. }
  apply(SpecializedTelescopeDomains.strip_scoped _ _ _ _ strip).
  - pose proof(FlatConstructorInstallation.hasFvar_range _ closed);lia.
  - exact(proj1(SourceFrame.bounded_spec _ 0)bounded).
Qed.
Theorem rebase:forall m psi xs rho base,m<StoredLfpDatum.members datum->
  length xs=length(StoredLfpDatum.params datum psi)->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList xs rho)->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList xs base).
Proof.
  intros m psi xs rho base bound count sat.
  assert(owncount:length xs=length(StoredLfpDatum.ownParams datum m psi)).
  { rewrite(StoredLfpDatum.parameter_length C M H datum cval clause m bound psi);exact count. }
  pose proof(StoredLfpDatum.parameter_sat C M H datum cval clause m bound psi _ sat)as ownsat.
  pose proof(FittedSpine.fixed(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    _ xs rho owncount ownsat)as fit.
  apply(StoredParameterFit.own_fitted C M H cval datum clause signature m psi base xs bound).
  exact(proj1(SpecializedTelescopeDomains.bounded_fit_base(StoredLfpDatum.frozenValues datum)
    (StoredLfpDatum.frozenEnv datum)psi _ 0(scoped m bound psi)[]rho base eq_refl xs)fit).
Qed.
End Parameters.
End StoredParameterBase.
Print Assumptions StoredParameterBase.rebase.
