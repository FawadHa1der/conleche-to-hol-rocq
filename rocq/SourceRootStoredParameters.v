(** The actual first-former opening converts satisfaction of source
    parameter variables into the stored common parameter context. Frozen
    support transports the raw fit before the clause identifies members. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  HoleMono SourceFrame SourceVariableBindings FittedSpine CanonicalHoleContext
  StoredLfpDatum StoredFormerSyntax StoredFormerSignature StoredContainerLeaf StoredParameterFit StoredParameterLiveFit.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRootStoredParameters.
Import BlockInstallation BlockPositivity.
Section Parameters.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Theorem opened:forall m cv caps np vars tail psi base values,
  m<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->
  length(StoredLfpDatum.params datum psi)=np->
  openPisAtFvars np(cv_type cv)0=Some(vars,tail)->length values=np->
  Sat cval env psi(SourceVariableBindings.ContextOf vars)(HoleMonotonicity.consList values base)->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList values base).
Proof.
  intros m cv caps np vars tail psi base values bound found count opened size sat.
  destruct(StoredFormerSyntax.telescope env cval datum syntax m bound)
    as[other[info[entry[rawBound[closed[declared[support shape]]]]]]].
  rewrite found in entry;inversion entry;subst other info.
  destruct(shape psi)as[s[type level]].
  assert(own_count:length(StoredLfpDatum.ownParams datum m psi)=np).
  { rewrite(StoredLfpDatum.parameter_length C M H datum cval clause m bound);exact count. }
  assert(strip:InductiveBlocks.stripPis np(cv_type cv)=Some(StoredLfpDatum.ownParams datum m psi,
    InductiveBlocks.mkPis(StoredLfpDatum.indexFields datum m psi)(ESort s))).
  { rewrite type,<-own_count,StoredContainerLeaf.mkPis_append;apply StoredContainerLeaf.strip_prefix. }
  assert(bounded:bvarBound(cv_type cv)=0)by(pose proof(proj1(SourceFrame.bounded_spec _ 0)rawBound);lia).
  unfold SourceVariableBindings.ContextOf in sat.
  rewrite(CanonicalHoleContext.parameters np(cv_type cv)vars tail _ _ closed bounded opened strip)in sat.
  apply(StoredParameterFit.own_fitted C M H cval datum clause signature m psi base values bound).
  apply(proj1(StoredParameterLiveFit.transfer C M H env cval datum syntax m psi base values bound)).
  apply FittedSpine.fixed;[rewrite own_count;exact size|exact sat].
Qed.
End Parameters.
End SourceRootStoredParameters.
Print Assumptions SourceRootStoredParameters.opened.
