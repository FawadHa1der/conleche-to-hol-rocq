(** The fitted generated prefix satisfies the stored own-family common
    parameters, using the actual opened first former and its raw reading. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  BlockRecursor HoleMono FlatTeleAcc SourceFrame SourceLevelSupport SourceVariableBindings
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax GeneratedParameterSatisfaction SourceRootStoredParameters.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePrefixOwnParameters.
Import BlockInstallation BlockPositivity BlockRecursors.
Section Parameters.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Theorem fitted:forall g pre m cv caps tail base xs,
  prefixBinders g=Some pre->m<StoredLfpDatum.members datum->
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->
  length(StoredLfpDatum.params datum phi)=genNumParams g->
  openPisAtFvars(genNumParams g)(cv_type cv)0=Some(genParams g,tail)->
  HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 pre)xs->
  StoredLfpDatum.ParameterSat C M H datum phi(HoleMonotonicity.consList(firstn(genNumParams g)xs)base).
Proof.
  intros g pre m cv caps tail base xs prefix member found count opened fit.
  destruct(StoredFormerSyntax.telescope env cval datum syntax m member)
    as[other[info[entry[rawBound[closed[declared rest]]]]]].
  rewrite found in entry;inversion entry;subst other info.
  assert(bounded:bvarBound(cv_type cv)=0)by(pose proof(proj1(SourceFrame.bounded_spec _ 0)rawBound);lia).
  pose proof(SourceLevelSupport.raw_type env model _ _ found(conj declared(conj closed bounded))phi)as typed.
  destruct(GeneratedParameterSatisfaction.satisfied C M H cval env phi g pre(cv_type cv)tail prefix closed bounded typed opened xs base fit)
    as[prefixCount satisfied].
  apply(SourceRootStoredParameters.opened C M H env cval datum clause signature syntax m cv caps(genNumParams g)(genParams g)tail
    phi base(firstn(genNumParams g)xs)member found count opened).
  - rewrite length_firstn,Nat.min_l;assumption||reflexivity.
  - exact satisfied.
Qed.
End Parameters.
End SourcePrefixOwnParameters.
Print Assumptions SourcePrefixOwnParameters.fitted.
