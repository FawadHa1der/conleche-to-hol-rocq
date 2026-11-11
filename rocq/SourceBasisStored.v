(** Concrete stored presentations for each actually loaded source basis
    package. Quot is excluded exactly as in the nested-container checker;
    every other pinned former has its derived LFP clause and metadata. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BasisSyntax BlockInstall BlockPositivity StoredLfpDatum StoredZeroFamily StoredNatFamily StoredEqFamily
  StoredContainerCoverage StoredPresentationVisibility SourceZeroPresentations SourceNatPresentation SourceEqPresentation
  SourceBasisStage SourceBasisFacts SourceInstalledInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisStored.
Import BlockInstallation BlockPositivity.
Module D:=StoredLfpDatum.
Module B:=BasisSyntax.
Module BS:=SourceBasisStage.
Module BF:=SourceBasisFacts.
Module Pn:=StoredContainerCoverage.
Module PV:=StoredPresentationVisibility.
Section Packages.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition blocks kind:list(D.Data V):=match kind with
  | BasisEq=>[StoredEqFamily.datum C M H eqName eqReflName B.u]
  | BasisNat=>[StoredNatFamily.datum C M natName natZeroName natSuccName]
  | BasisEmpty=>[StoredZeroFamily.datum C M emptyName 1]
  | BasisFalse=>[StoredZeroFamily.datum C M falseName 0]
  | BasisQuot=>[] end.
Lemma shape:forall kind datum,In datum(blocks kind)->
  length(D.names datum)=D.members datum /\D.width datum=D.members datum.
Proof. intros kind datum hi;destruct kind;cbn[blocks]in hi;try contradiction;destruct hi as[<-|[]];split;reflexivity. Qed.
Theorem clauses:forall env(model:EnvModel env),SourceInstalledInvariant.Holds C M H env model->
  forall kind,BF.Loaded env kind->forall datum,In datum(blocks kind)->D.Clause C M H datum(em_cval model).
Proof.
  intros env model installed kind loaded datum hi;destruct kind;cbn[blocks]in hi;try contradiction;destruct hi as[<-|[]].
  - apply(SourceEqPresentation.clause C M H env model installed).
    + exact(loaded B.eqRaw(or_introl eq_refl)).
    + exact(loaded B.eqReflRaw(or_intror(or_introl eq_refl))).
  - apply(SourceNatPresentation.clause C M H env model installed).
    + exact(loaded B.natRaw(or_introl eq_refl)).
    + exact(loaded B.natZeroRaw(or_intror(or_introl eq_refl))).
    + exact(loaded B.natSuccRaw(or_intror(or_intror(or_introl eq_refl)))).
  - apply(SourceZeroPresentations.empty_clause C M H env model);exact(loaded B.emptyRaw(or_introl eq_refl)).
  - apply(SourceZeroPresentations.false_clause C M H env model);exact(loaded B.falseRaw(or_introl eq_refl)).
Qed.
Theorem metadata:forall env kind,BF.Loaded env kind->forall ctx,
  (forall n,ctxFind ctx n=Env_find env n)->forall datum,In datum(blocks kind)->Pn.BlockOk env ctx datum.
Proof.
  intros env kind loaded ctx find datum hi;destruct kind;cbn[blocks]in hi;try contradiction;destruct hi as[<-|[]].
  - apply(SourceEqPresentation.metadata C M H env ctx find).
    + exact(loaded B.eqRaw(or_introl eq_refl)).
    + exact(loaded B.eqReflRaw(or_intror(or_introl eq_refl))).
  - apply(SourceNatPresentation.metadata C M env ctx find).
    + exact(loaded B.natRaw(or_introl eq_refl)).
    + exact(loaded B.natZeroRaw(or_intror(or_introl eq_refl))).
    + exact(loaded B.natSuccRaw(or_intror(or_intror(or_introl eq_refl)))).
  - apply(SourceZeroPresentations.empty_metadata C M env ctx find);exact(loaded B.emptyRaw(or_introl eq_refl)).
  - apply(SourceZeroPresentations.false_metadata C M env ctx find);exact(loaded B.falseRaw(or_introl eq_refl)).
Qed.
Lemma visible:forall env kind,BF.Loaded env kind->forall datum,In datum(blocks kind)->PV.Visible env datum.
Proof.
  intros env kind loaded datum hi.
  apply(PV.own V env(mkNestCtx[][]0[][]LZero(Env_find env))datum);[intros;reflexivity|exact(proj2(shape kind datum hi))|].
  exact(metadata env kind loaded (mkNestCtx[][]0[][]LZero(Env_find env)) (fun _=>eq_refl)datum hi).
Qed.
Definition recorded:forall env(model:EnvModel env),SourceInstalledInvariant.Holds C M H env model->
  forall kind,BF.Loaded env kind->PV.Recorded C M H env(em_cval model).
Proof.
  intros env model installed kind loaded.
  unshelve refine({|PV.presentations:={|Pn.blocks:=blocks kind|}|}).
  - intros datum hi;exact(proj1(shape kind datum hi)).
  - exact(clauses env model installed kind loaded).
  - exact(visible env kind loaded).
Defined.
End Packages.
End SourceBasisStored.
Print Assumptions SourceBasisStored.recorded.
