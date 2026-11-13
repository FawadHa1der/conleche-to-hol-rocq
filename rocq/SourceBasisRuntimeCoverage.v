(** Every actually loaded pinned family supplies the constructed runtime
    constructor companion in the exact recorded block order. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics Access
  BlockInstall BasisSyntax SourceBasisFacts SourceBasisStored SourceBasisConstructorRuntime
  StoredConstructorRuntime SourceInstalledInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisRuntimeCoverage.
Import BlockInstallation.
Section Basis.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem loaded:forall env(model:EnvModel env),SourceInstalledInvariant.Holds C M H env model->
  forall kind,SourceBasisFacts.Loaded env kind->
  StoredConstructorRuntime.Coverage C M H env(em_cval model)(SourceBasisStored.blocks C M H kind).
Proof.
  intros env model installed kind present datum member;destruct kind;cbn[SourceBasisStored.blocks]in member;
    try contradiction;destruct member as[<-|[]].
  - apply(SourceBasisConstructorRuntime.equality C M H env(em_cval model)).
    exact(present BasisSyntax.eqReflRaw(or_intror(or_introl eq_refl))).
  - apply(SourceBasisConstructorRuntime.natural_runtime C M H env model installed).
    + exact(present BasisSyntax.natZeroRaw(or_intror(or_introl eq_refl))).
    + exact(present BasisSyntax.natSuccRaw(or_intror(or_intror(or_introl eq_refl)))).
  - apply SourceBasisConstructorRuntime.zero.
  - apply SourceBasisConstructorRuntime.zero.
Qed.
End Basis.
End SourceBasisRuntimeCoverage.
Print Assumptions SourceBasisRuntimeCoverage.loaded.
