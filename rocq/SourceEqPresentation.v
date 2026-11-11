(** The installed equality values and exact pinned constructor metadata
    provide the stored indexed LFP presentation used by nested blocks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge EqModel Syntax Denotes Semantics
  BasisSyntax BlockInstall BlockPositivity StoredLfpDatum StoredEqFamily StoredEqClause StoredContainerCoverage
  SourceBasisEnvironment SourceInstalledInvariant SourcePartialInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourceEqPresentation.
Import BlockInstallation BlockPositivity.
Module D:=StoredLfpDatum.
Module B:=BasisSyntax.
Section Presentation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Abbreviation datum:=(StoredEqFamily.datum C M H eqName eqReflName B.u).
Theorem clause:forall env(model:EnvModel env),SourceInstalledInvariant.Holds C M H env model->
  Env_find env eqName=Some B.eqRaw->Env_find env eqReflName=Some B.eqReflRaw->
  D.Clause C M H datum(em_cval model).
Proof.
  intros env model installed he hr;apply(StoredEqClause.clause C M H).
  - intros psi A a b hA ha hb.
    rewrite(SourceInstalledInvariant.agreement C M H env model installed eqName B.eqRaw he eq_refl psi).
    rewrite(SourceBasisEnvironment.eq_value C M H).
    exact(@EqValues.eqV_app V C M H(psi uParamName)A a b hA ha hb).
  - intro psi.
    rewrite(SourceInstalledInvariant.agreement C M H env model installed eqReflName B.eqReflRaw hr eq_refl psi).
    apply SourceBasisEnvironment.refl_value.
Qed.
Theorem metadata:forall env ctx,(forall n,ctxFind ctx n=Env_find env n)->
  Env_find env eqName=Some B.eqRaw->Env_find env eqReflName=Some B.eqReflRaw->
  StoredContainerCoverage.BlockOk env ctx datum.
Proof.
  intros env ctx find he hr.
  assert(container:nestContainer ctx eqName=Some(2,[(toConstantVal B.eqReflRaw,0)])).
  { unfold nestContainer;rewrite find,he.
    cbn[B.eqRaw caps_ctors caps_nparams filterMap];rewrite!find,hr;reflexivity. }
  constructor.
  - constructor;[intro impossible;contradiction|constructor].
  - intros m hm cv caps hf;assert(m=0)by(change(m<1)in hm;lia);subst m.
    change(Env_find env eqName=Some(CIInd cv caps))in hf;rewrite he in hf;inversion hf;reflexivity.
  - intros c hc;assert(c=0)by(change(c<1)in hc;lia);subst c.
    exists 2,[(toConstantVal B.eqReflRaw,0)];split;[exact container|split;[reflexivity|]].
    intros j cv nf hj;destruct j as[|j];[inversion hj;subst;exact hr|destruct j;discriminate].
  - intros c hc count empty;assert(c=0)by(change(c<1)in hc;lia);subst c.
    change(nestContainer ctx eqName=Some(count,[]))in empty;rewrite container in empty;discriminate.
Qed.
End Presentation.
End SourceEqPresentation.
Print Assumptions SourceEqPresentation.clause.
