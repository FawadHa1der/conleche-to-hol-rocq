(** A semantic name result carries the same shared physical stores for all
    three constructors, as well as preservation of every existing name view. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNameGraphAppend
  AguaLArenaNameDenotation AguaLArenaNameStores.
Import X64Words AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNameGraphAppend AguaLArenaNameDenotation AguaLArenaNameStores.
Unset Implicit Arguments.
Module AguaLArenaNameStorePost.
Definition NamePost before target value m := exists graph,
  NameViewsExtend before graph /\ NameStores graph m /\ NameDenotes graph value target.
Definition StringStoresPost before parent component value m := NamePost before (NameStr parent component) value m.
Definition NumberStoresPost before parent num value m := NamePost before (NameNum parent (Z.to_nat (U num))) value m.
Definition AnonStoresPost before value m := NamePost before NameAnon value m.
Theorem name_post_hit graph target value m : NameStores graph m -> NameDenotes graph value target -> NamePost graph target value m.
Proof. intros All D;exists graph;split;[intros h n View;exact View|exact (conj All D)]. Qed.
Theorem name_post_append graph scratch node dd h target value m :
  NameStores (appendNameGraph graph scratch node dd h) m ->
  NameDenotes (appendNameGraph graph scratch node dd h) value target -> NamePost graph target value m.
Proof.
  intros All D;exists (appendNameGraph graph scratch node dd h);split;
    [apply name_graph_views_extend;apply append_name_graph_extend|exact (conj All D)].
Qed.
Print Assumptions name_post_append.
End AguaLArenaNameStorePost.
