(** Finite observational model of con-ron Tbl: ordered nodes, a separate
    derived column, and key-to-handle lookup.  Association storage realizes
    exactly the empty/insert/lookup laws used by the arena refinement. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
Import ListNotations.
Set Implicit Arguments.
Module AguaLArenaTable.
Record table (A I D:Type) := Table { nodes:list A; derived:list D; entries:list (A*I) }.
Arguments Table {A I D} _ _ _.
Arguments nodes {A I D} _.
Arguments derived {A I D} _.
Arguments entries {A I D} _.
Definition empty A I D : table A I D := Table [] [] [].
Fixpoint findEntry {A I} (eq:A->A->bool) key (xs:list (A*I)) := match xs with
| []=>None | (a,i)::rest=>if eq key a then Some i else findEntry eq key rest end.
Definition putEntry {A I} (eq:A->A->bool) key (value:I) xs :=
  (key,value)::filter (fun pair=>negb (eq (fst pair) key)) xs.
Definition find {A I D} eq (t:table A I D) key := findEntry eq key (entries t).
Definition push {A I D} eq (t:table A I D) a d i :=
  Table (nodes t++[a]) (derived t++[d]) (putEntry eq a i (entries t)).
Definition EqbLaw {A} (eq:A->A->bool) := forall a b,eq a b=true <-> a=b.
Lemma eqb_refl A eq : @EqbLaw A eq -> forall a,eq a a=true.
Proof. intros Law a; apply Law; reflexivity. Qed.
Lemma eqb_different A eq : @EqbLaw A eq -> forall a b,a<>b -> eq a b=false.
Proof. intros Law a b Different; destruct (eq a b) eqn:E; [apply Law in E; contradiction|reflexivity]. Qed.
Lemma find_filtered A I eq key new (xs:list (A*I)) : EqbLaw eq -> key<>new ->
  findEntry eq key (filter (fun pair=>negb (eq (fst pair) new)) xs)=findEntry eq key xs.
Proof.
  intros Law Different; induction xs as [|[a i] rest IH]; [reflexivity|].
  cbn [filter fst]; destruct (eq a new) eqn:Eq; cbn [negb filter].
  - apply Law in Eq; subst a; cbn [findEntry]; rewrite (eqb_different Law Different); exact IH.
  - cbn [findEntry]; destruct (eq key a); [reflexivity|exact IH].
Qed.
Theorem find_insert A I eq key new value (xs:list (A*I)) : EqbLaw eq ->
  findEntry eq key (putEntry eq new value xs)=if eq key new then Some value else findEntry eq key xs.
Proof.
  intro Law; cbn [putEntry findEntry]; destruct (eq key new) eqn:Eq; [reflexivity|].
  apply find_filtered; [exact Law|intro Same; subst key; rewrite (eqb_refl Law new) in Eq; discriminate].
Qed.
Theorem find_push A I D eq (t:table A I D) a d i key : EqbLaw eq ->
  find eq (push eq t a d i) key=if eq key a then Some i else find eq t key.
Proof. apply find_insert. Qed.
Theorem push_nodes A I D eq (t:table A I D) a d i : nodes (push eq t a d i)=nodes t++[a].
Proof. reflexivity. Qed.
Theorem push_derived A I D eq (t:table A I D) a d i : derived (push eq t a d i)=derived t++[d].
Proof. reflexivity. Qed.
Theorem push_size A I D eq (t:table A I D) a d i : List.length (nodes (push eq t a d i))=S (List.length (nodes t)).
Proof. cbn [push nodes]; rewrite app_length; cbn [List.length]; lia. Qed.
Print Assumptions find_push.
End AguaLArenaTable.
