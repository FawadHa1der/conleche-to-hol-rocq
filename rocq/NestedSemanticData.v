(** Representation bridge to the existing named former-value constructor.
    Only retained semantic fields and result indices are represented here.
    No flat derivation is asserted, and the unused original-field slot is
    deliberately empty. Accessibility is proved from the full PosD data. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockPositivity FlatBlockAccess NestedRootData SourceNestedBlockAccessibility.
Import ListNotations.
Unset Implicit Arguments.
Module NestedSemanticData.
Definition datum d:=FlatBlockAccessibility.mkCtorDatum(NestedRootData.arity d)(NestedRootData.crest d)
  (NestedRootData.kinds d)[](NestedRootData.fields d)(NestedRootData.result d).
Definition table(data:list(list NestedRootData.Datum))m:=map datum(nth m data[]).
Lemma fields:forall ctx data m,
  FlatBlockAccessibility.fields ctx(table data)m=SourceNestedBlockAccessibility.fields ctx(fun m=>nth m data[])m.
Proof. intros;unfold FlatBlockAccessibility.fields,SourceNestedBlockAccessibility.fields,table;rewrite map_map;reflexivity. Qed.
Lemma results:forall ctx data m,
  FlatBlockAccessibility.results ctx(table data)m=SourceNestedBlockAccessibility.results ctx(fun m=>nth m data[])m.
Proof. intros;unfold FlatBlockAccessibility.results,SourceNestedBlockAccessibility.results,table;rewrite map_map;reflexivity. Qed.
End NestedSemanticData.
Print Assumptions NestedSemanticData.fields.
