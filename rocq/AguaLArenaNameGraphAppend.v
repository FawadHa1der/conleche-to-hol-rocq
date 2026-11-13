(** The exact table pushes for all three name constructors, preserving
    existing rows independently of hash-cons lookup or derived metadata. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaPairFind
  AguaLArenaNameGraph AguaLArenaNameGraphExtension.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaPairFind AguaLArenaNameGraph AguaLArenaNameGraphExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameGraphAppend.
Fixpoint nameComponentEq (a b:list nat) := match a,b with
| nil,nil=>true | x::xs,y::ys=>Nat.eqb x y && nameComponentEq xs ys | _,_=>false end.
Definition nameStrEq (a b:word*list nat) := eqb (fst a) (fst b) && nameComponentEq (snd a) (snd b).
Lemma name_component_eq a b : nameComponentEq a b=true <-> a=b.
Proof.
  revert b; induction a as [|x xs IH]; intros [|y ys]; cbn [nameComponentEq];
    try (split; discriminate); [tauto|].
  rewrite Bool.andb_true_iff,Nat.eqb_eq,IH; split; [intros [-> ->]; reflexivity|intro E; inversion E; auto].
Qed.
Lemma name_str_eq a b : nameStrEq a b=true <-> a=b.
Proof.
  destruct a as [a xs],b as [b ys]; unfold nameStrEq; cbn [fst snd].
  rewrite Bool.andb_true_iff,X64Words.eqb_spec,name_component_eq; split;
    [intros [-> ->]; reflexivity|intro E; inversion E; auto].
Qed.
Definition pushNameRows rows node dd h := match node with
| NodeAnon=>NameTables (push (fun _ _=>true) (anonRows rows) tt dd h) (strRows rows) (numRows rows)
| NodeStr p s=>NameTables (anonRows rows) (push nameStrEq (strRows rows) (p,s) dd h) (numRows rows)
| NodeNum p n=>NameTables (anonRows rows) (strRows rows) (push pairEq (numRows rows) (p,n) dd h)
end.
Definition appendNameGraph graph (scratch:bool) node dd h :=
  if scratch then NameGraph (persistentNames graph) (pushNameRows (scratchNames graph) node dd h) (nameScratchOpen graph)
  else NameGraph (pushNameRows (persistentNames graph) node dd h) (scratchNames graph) (nameScratchOpen graph).
Theorem push_name_rows_extend rows node dd h : NameRowsExtend rows (pushNameRows rows node dd h).
Proof.
  destruct node; constructor; cbn [pushNameRows anonRows strRows numRows];
    apply nodes_extend_refl || apply nodes_extend_push.
Qed.
Theorem append_name_graph_extend graph scratch node dd h : NameGraphExtend graph (appendNameGraph graph scratch node dd h).
Proof.
  destruct scratch; unfold NameGraphExtend,appendNameGraph; cbn [nameScratchOpen persistentNames scratchNames];
    split; [reflexivity| |reflexivity|]; split; apply name_rows_extend_refl || apply push_name_rows_extend.
Qed.
Print Assumptions append_name_graph_extend.
End AguaLArenaNameGraphAppend.
