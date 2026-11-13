(** Finite stored syntax and frozen values respect pointwise universe assignments.
    This property is constructed by installers; it does not identify
    Name-indexed functions or add a functional-extensionality axiom. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax StoredLfpDatum.
Unset Implicit Arguments.
Module StoredLevelSyntax.
Section Syntax.
Context{V:Type}.
Variable datum:StoredLfpDatum.Data V.
Record Equal(phi psi:Name->nat):Prop:={
  sort:StoredLfpDatum.level datum phi=StoredLfpDatum.level datum psi;
  index_level:forall c,StoredLfpDatum.indexLevel datum c phi=StoredLfpDatum.indexLevel datum c psi;
  parameters:StoredLfpDatum.params datum phi=StoredLfpDatum.params datum psi;
  own_parameters:forall c,StoredLfpDatum.ownParams datum c phi=StoredLfpDatum.ownParams datum c psi;
  index_fields:forall c,StoredLfpDatum.indexFields datum c phi=StoredLfpDatum.indexFields datum c psi;
  fields:forall c j,StoredLfpDatum.fields datum phi c j=StoredLfpDatum.fields datum psi c j;
  results:forall c j,StoredLfpDatum.resultIndices datum phi c j=StoredLfpDatum.resultIndices datum psi c j;
  frozen_values:forall n,StoredLfpDatum.frozenValues datum n phi=StoredLfpDatum.frozenValues datum n psi
}.
Definition Holds:=forall phi psi,(forall n,phi n=psi n)->Equal phi psi.
End Syntax.
End StoredLevelSyntax.
