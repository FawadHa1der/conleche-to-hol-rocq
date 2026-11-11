(** The installed pinned Nat block supplies the concrete stored LFP
    clause and the exact constructor order returned by nestContainer. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BasisSyntax BlockInstall BlockPositivity StoredLfpDatum StoredNatFamily StoredContainerCoverage
  SourceBasisEnvironment SourceInstalledInvariant SourcePartialInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNatPresentation.
Import BlockInstallation BlockPositivity.
Module D:=StoredLfpDatum.
Module B:=BasisSyntax.
Section Presentation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Abbreviation datum:=(StoredNatFamily.datum C M natName natZeroName natSuccName).
Theorem clause:forall env(model:EnvModel env),SourceInstalledInvariant.Holds C M H env model->
  Env_find env natName=Some B.natRaw->Env_find env natZeroName=Some B.natZeroRaw->
  Env_find env natSuccName=Some B.natSuccRaw->D.Clause C M H datum(em_cval model).
Proof.
  intros env model installed hn hz hs;apply(StoredNatFamily.clause C M H);intro psi.
  - rewrite(SourceInstalledInvariant.agreement C M H env model installed natName B.natRaw hn eq_refl psi).
    apply SourceBasisEnvironment.nat_value.
  - rewrite(SourceInstalledInvariant.agreement C M H env model installed natZeroName B.natZeroRaw hz eq_refl psi).
    apply SourceBasisEnvironment.zero_value.
  - rewrite(SourceInstalledInvariant.agreement C M H env model installed natSuccName B.natSuccRaw hs eq_refl psi).
    apply SourceBasisEnvironment.succ_value.
Qed.
Theorem metadata:forall env ctx,(forall n,ctxFind ctx n=Env_find env n)->
  Env_find env natName=Some B.natRaw->Env_find env natZeroName=Some B.natZeroRaw->
  Env_find env natSuccName=Some B.natSuccRaw->StoredContainerCoverage.BlockOk env ctx datum.
Proof.
  intros env ctx find hn hz hs.
  assert(container:nestContainer ctx natName=Some(0,[(toConstantVal B.natZeroRaw,0);(toConstantVal B.natSuccRaw,1)])).
  { unfold nestContainer;rewrite find,hn.
    cbn[B.natRaw caps_ctors caps_nparams filterMap];rewrite!find,hz,hs;reflexivity. }
  constructor.
  - constructor;[intro impossible;contradiction|constructor].
  - intros m hm cv caps hf;assert(m=0)by(change(m<1)in hm;lia);subst m.
    change(Env_find env natName=Some(CIInd cv caps))in hf;rewrite hn in hf;inversion hf;reflexivity.
  - intros c hc;assert(c=0)by(change(c<1)in hc;lia);subst c.
    exists 0,[(toConstantVal B.natZeroRaw,0);(toConstantVal B.natSuccRaw,1)];split;[exact container|split;[reflexivity|]].
    intros j cv nf hj;destruct j as[|[|j]];[inversion hj;subst;exact hz|inversion hj;subst;exact hs|].
    destruct j;discriminate.
  - intros c hc count hr;assert(c=0)by(change(c<1)in hc;lia);subst c.
    change(nestContainer ctx natName=Some(count,[]))in hr;rewrite container in hr;discriminate.
Qed.
End Presentation.
End SourceNatPresentation.
Print Assumptions SourceNatPresentation.clause.
