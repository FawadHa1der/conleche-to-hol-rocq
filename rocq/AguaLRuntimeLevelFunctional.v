(** Existing arena handles and temporary triples have disjoint encodings.
    Their finite node interpretation is functional without an assumed
    comparator or runtime execution witness. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaLevelGraph AguaLArenaLevelGraphView
 AguaLTemporaryLevelRecord AguaLTemporaryLevelGeometry AguaLArenaLevelNodeGraph AguaLRuntimeLevelMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaLevelGraph AguaLArenaLevelGraphView
 AguaLTemporaryLevelRecord AguaLTemporaryLevelGeometry AguaLArenaLevelNodeGraph AguaLRuntimeLevelMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLRuntimeLevelFunctional.
Local Opaque U W add sub.
Theorem level_node_values_injective a b:levelNodeValues a=levelNodeValues b->a=b.
Proof. destruct a,b;cbn[levelNodeValues];intro Equal;try reflexivity;try discriminate;injection Equal;congruence. Qed.
Theorem temporary_record_unique m handle tag left right tag' left' right':
 TemporaryLevelRecord m handle tag left right->TemporaryLevelRecord m handle tag' left' right'->tag=tag'/\left=left'/\right=right'.
Proof.
 intros[top[Bound[Handle[Inside[Tag[Left Right]]]]]][top'[Bound'[Handle'[Inside'[Tag'[Left' Right']]]]]].
 assert(Same:top=top').
 { rewrite <- (temporary_handle_decode top Bound),<-(temporary_handle_decode top' Bound');rewrite <-Handle,<-Handle';reflexivity. }
 subst top';repeat split;congruence.
Qed.
Theorem temporary_node_high m handle node:TemporaryNode m handle node->4294967296<=U handle.
Proof.
 destruct node;cbn[TemporaryNode];intros[top[Bound[Handle Rest]]];rewrite Handle,(temporary_offset_add top 4294967296 Bound ltac:(lia));pose proof(U_range top);lia.
Qed.
Theorem temporary_node_functional m handle a b:TemporaryNode m handle a->TemporaryNode m handle b->a=b.
Proof.
 intros A B;apply level_node_values_injective;destruct a,b;cbn[TemporaryNode]in A,B;cbn[levelNodeValues].
 all:destruct(temporary_record_unique _ _ _ _ _ _ _ _ A B)as[Tag[Left Right]];try discriminate Tag;congruence.
Qed.
Theorem runtime_level_node_functional levels m handle a b:RuntimeLevelNode levels m handle a->RuntimeLevelNode levels m handle b->a=b.
Proof.
 intros[[d A]|A][[e B]|B].
 - rewrite A in B;injection B;congruence.
 - pose proof(level_view_fit _ _ _ _ A);pose proof(temporary_node_high _ _ _ B);unfold AguaLArenaHandle.hmodulus in *;lia.
 - pose proof(level_view_fit _ _ _ _ B);pose proof(temporary_node_high _ _ _ A);unfold AguaLArenaHandle.hmodulus in *;lia.
 - exact(temporary_node_functional m handle a b A B).
Qed.
End AguaLRuntimeLevelFunctional.
Print Assumptions AguaLRuntimeLevelFunctional.runtime_level_node_functional.
