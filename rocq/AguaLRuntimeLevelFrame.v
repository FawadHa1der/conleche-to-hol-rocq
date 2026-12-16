(** Existing finite level meanings survive actual temporary arena growth;
    this includes prior temporary nodes and physical parameter-name reads. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLFrontNameMeaning
 AguaLTemporaryLevelMemory AguaLTemporaryLevelRecord AguaLTemporaryLevelStores AguaLRuntimeLevelMeaning.
Import X64Words AguaL AguaLArenaMemory AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLFrontNameMeaning
 AguaLTemporaryLevelMemory AguaLTemporaryLevelRecord AguaLTemporaryLevelStores AguaLRuntimeLevelMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLRuntimeLevelFrame.
Theorem runtime_level_node_retained levels original current:
 U(readWord original(tier0 1)(W 192))<=U(readWord current(tier0 1)(W 192))->
 TemporaryLevelPrefix original current(readWord original(tier0 1)(W 192))->
 forall handle node,RuntimeLevelNode levels original handle node->RuntimeLevelNode levels current handle node.
Proof.
 intros Growth Prefix handle node[Arena|Temporary];[left;exact Arena|right].
 destruct node;cbn[TemporaryNode]in *.
   all:eapply temporary_level_record_retained;[reflexivity|exact Growth|exact Prefix|exact Temporary].
Qed.
Theorem runtime_level_read_retained_invariant names levels original current:
 NameLevelInvariant names levels original->TemporaryLevelFrame original current->
 U(readWord original(tier0 1)(W 192))<=U(readWord current(tier0 1)(W 192))->
 TemporaryLevelPrefix original current(readWord original(tier0 1)(W 192))->
 forall handle value,RuntimeLevelRead levels original handle value->RuntimeLevelRead levels current handle value.
Proof.
 intros State Frame Growth Prefix handle value Read.
 pose proof(temporary_level_shared_state_invariant names levels original current Frame State)as After.
 induction Read.
 - apply runtime_zero;eapply runtime_level_node_retained;eassumption.
 - eapply runtime_succ;[eapply runtime_level_node_retained;eassumption|exact IHRead].
 - eapply runtime_max;[eapply runtime_level_node_retained;eassumption|exact IHRead1|exact IHRead2].
 - eapply runtime_imax;[eapply runtime_level_node_retained;eassumption|exact IHRead1|exact IHRead2].
 - eapply runtime_param;[eapply runtime_level_node_retained;eassumption|].
   eapply front_name_meaning_extend;[exact(invariant_names _ _ _ State)|exact(invariant_names _ _ _ After)|exact(fun _ _ H=>H)|exact H0].
Qed.

(** The constructed-state interface for existing callers. *)
Theorem runtime_level_read_retained names levels original current:
 NameLevelState names levels original->TemporaryLevelFrame original current->
 U(readWord original(tier0 1)(W 192))<=U(readWord current(tier0 1)(W 192))->
 TemporaryLevelPrefix original current(readWord original(tier0 1)(W 192))->
 forall handle value,RuntimeLevelRead levels original handle value->RuntimeLevelRead levels current handle value.
Proof.
 intros State.
 exact (runtime_level_read_retained_invariant names levels original current
   (constructed_state_invariant _ _ _ State)).
Qed.
End AguaLRuntimeLevelFrame.
Print Assumptions
  AguaLRuntimeLevelFrame.runtime_level_read_retained
  AguaLRuntimeLevelFrame.runtime_level_read_retained_invariant.
