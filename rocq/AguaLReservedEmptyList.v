(** Empty universe-list meaning is independent of later level/name graphs;
    equality of actual list readback transports it. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax X64Words AguaLArenaUniverseListPhysical AguaLArenaUniverseListSyntax.
Import ListNotations X64Words AguaLArenaUniverseListPhysical AguaLArenaUniverseListSyntax.
Unset Implicit Arguments.
Module AguaLReservedEmptyList.
Theorem read_universe_handles_empty read handles:
 readUniverseHandles read handles=Some[]->handles=[].
Proof.
 destruct handles as[|head rest];[reflexivity|].
 cbn[readUniverseHandles];destruct(read head);destruct(readUniverseHandles read rest);discriminate.
Qed.
Theorem empty_universe_list_physical levels m nf lf h:
 denoteMemoryUniverseList levels m nf lf h=Some[]->physicalUniverseListView m h=Some[].
Proof.
 unfold denoteMemoryUniverseList;destruct(physicalUniverseListView m h)as[handles|]eqn:View;[|discriminate].
 intro Empty;apply read_universe_handles_empty in Empty;subst handles;reflexivity.
Qed.
Theorem empty_universe_list_frame levels levels' before after h:
 physicalUniverseListView after h=physicalUniverseListView before h->
 denoteMemoryUniverseList levels before 0 0 h=Some[]->
 forall nf lf,denoteMemoryUniverseList levels' after nf lf h=Some[].
Proof.
 intros Frame Empty nf lf;unfold denoteMemoryUniverseList;rewrite Frame,(empty_universe_list_physical levels before 0 0 h Empty);reflexivity.
Qed.
End AguaLReservedEmptyList.
Print Assumptions AguaLReservedEmptyList.empty_universe_list_frame.
