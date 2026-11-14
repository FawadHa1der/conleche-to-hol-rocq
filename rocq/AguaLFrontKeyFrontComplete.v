(** The exact six-group frontend dispatcher satisfies its read certificate. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontKeyDispatchCode AguaLFrontKeyDispatchComplete
 AguaLFrontKeyGroups AguaLFrontKeyGroupsComplete AguaLFrontKeyAtComplete.
Import ListNotations X64Words AguaL AguaLFrontKeyDispatchCode AguaLFrontKeyDispatchComplete
 AguaLFrontKeyGroups AguaLFrontKeyGroupsComplete AguaLFrontKeyAtComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyFrontComplete.
Theorem front_groups_bound:groupsBound frontKeyGroups.
Proof.
 unfold groupsBound,frontKeyGroups;repeat constructor;cbn[groupTree];
 auto using group1_checked,group2_checked,group3_checked,group4_checked,group5_checked,group6_checked.
Qed.
Theorem front_key_at_complete p fuel name s index count:
 lookup p name=Some frontKeyAt ->groupsReady p frontKeyGroups ->
 U index+1<Z.of_nat(List.length(bytes(heap s)243)) ->
 U index+U count<Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name[index;count]s=
 Ok([keyAtValue frontKeyGroups(heap s)index count],s).
Proof. intros Lookup Ready;apply key_at_complete;auto using front_groups_bound. Qed.
End AguaLFrontKeyFrontComplete.
Print Assumptions AguaLFrontKeyFrontComplete.front_key_at_complete.
