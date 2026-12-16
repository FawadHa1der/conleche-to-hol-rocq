(** Actual temporary allocation constructs the corresponding finite level
    and transports the denotation of every input child across its writes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLFrontNameMeaning AguaLArenaLevelGraph
 AguaLTemporaryLevelCode AguaLTemporaryLevelRecord AguaLArenaLevelNodeGraph AguaLRuntimeLevelMeaning
 AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLFrontNameMeaning AguaLArenaLevelGraph
 AguaLTemporaryLevelCode AguaLTemporaryLevelRecord AguaLArenaLevelNodeGraph AguaLRuntimeLevelMeaning
 AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLRuntimeLevelConstruction.
Theorem runtime_level_construct levels m handle node value:
 RuntimeLevelNode levels m handle node->LevelNodeMeaning levels m node value->RuntimeLevelRead levels m handle value.
Proof.
 destruct node;cbn[LevelNodeMeaning];intros Node Meaning.
 - subst value;apply runtime_zero;exact Node.
 - destruct Meaning as[a[-> Child]];eapply runtime_succ;eassumption.
 - destruct Meaning as[a[b[-> [Left Right]]]];eapply runtime_max;eassumption.
 - destruct Meaning as[a[b[-> [Left Right]]]];eapply runtime_imax;eassumption.
 - destruct Meaning as[decodedName[-> Name]];eapply runtime_param;eassumption.
Qed.
Theorem runtime_node_meaning_retained_invariant names levels original current node value:
 NameLevelInvariant names levels original->RuntimeLevelGrowth original current->
 LevelNodeMeaning levels original node value->LevelNodeMeaning levels current node value.
Proof.
 intros State Growth Meaning.
 pose proof(runtime_growth_shared_invariant _ _ _ _ State Growth)as After.
 destruct node;cbn[LevelNodeMeaning]in *.
 - exact Meaning.
 - destruct Meaning as[a[Value Child]];exists a;split;[exact Value|exact(runtime_growth_read_invariant names levels original current State Growth _ _ Child)].
 - destruct Meaning as[a[b[Value[Left Right]]]];exists a,b;split;[exact Value|split;[exact(runtime_growth_read_invariant names levels original current State Growth _ _ Left)|exact(runtime_growth_read_invariant names levels original current State Growth _ _ Right)]].
 - destruct Meaning as[a[b[Value[Left Right]]]];exists a,b;split;[exact Value|split;[exact(runtime_growth_read_invariant names levels original current State Growth _ _ Left)|exact(runtime_growth_read_invariant names levels original current State Growth _ _ Right)]].
 - destruct Meaning as[decodedName[Value Name]];exists decodedName;split;[exact Value|].
   eapply front_name_meaning_extend;[exact(invariant_names _ _ _ State)|exact(invariant_names _ _ _ After)|exact(fun _ _ H=>H)|exact Name].
Qed.
Theorem runtime_allocate_node p fuel s node returned final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->
 invoke p(exec p fuel)"lh_mk"(levelNodeValues node)s=Ok(returned,final)->
 locals final=locals s/\RuntimeLevelGrowth(heap s)(heap final)/\
 exists handle,returned=[handle]/\TemporaryNode(heap final)handle node.
Proof.
 destruct node;cbn[levelNodeValues TemporaryNode];apply runtime_growth_allocate.
Qed.
Theorem runtime_allocate_meaning_invariant p fuel names levels s node value returned final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->NameLevelInvariant names levels(heap s)->
 LevelNodeMeaning levels(heap s)node value->
 invoke p(exec p fuel)"lh_mk"(levelNodeValues node)s=Ok(returned,final)->
 locals final=locals s/\RuntimeLevelGrowth(heap s)(heap final)/\NameLevelInvariant names levels(heap final)/\
 exists handle,returned=[handle]/\RuntimeLevelRead levels(heap final)handle value.
Proof.
 intros Lookup State Meaning Run.
 destruct(runtime_allocate_node _ _ _ _ _ _ Lookup Run)as[Locals[Growth[handle[Returned Node]]]].
 split;[exact Locals|split;[exact Growth|split;[eapply runtime_growth_shared_invariant;eassumption|]]].
 exists handle;split;[exact Returned|eapply runtime_level_construct;[right;exact Node|]].
 exact(runtime_node_meaning_retained_invariant names levels(heap s)(heap final)node value State Growth Meaning).
Qed.

(** The constructed-state interface for existing callers. *)
Theorem runtime_allocate_meaning p fuel names levels s node value returned final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->NameLevelState names levels(heap s)->
 LevelNodeMeaning levels(heap s)node value->
 invoke p(exec p fuel)"lh_mk"(levelNodeValues node)s=Ok(returned,final)->
 locals final=locals s/\RuntimeLevelGrowth(heap s)(heap final)/\NameLevelState names levels(heap final)/\
 exists handle,returned=[handle]/\RuntimeLevelRead levels(heap final)handle value.
Proof.
 intros Lookup State Meaning Run.
 destruct (runtime_allocate_meaning_invariant p fuel names levels s node value returned final
   Lookup (constructed_state_invariant _ _ _ State) Meaning Run)
   as [Locals [Growth [_ Result]]].
 exact (conj Locals (conj Growth (conj (runtime_growth_shared _ _ _ _ State Growth) Result))).
Qed.

Theorem runtime_node_meaning_retained names levels original current node value:
 NameLevelState names levels original->RuntimeLevelGrowth original current->
 LevelNodeMeaning levels original node value->LevelNodeMeaning levels current node value.
Proof.
 intros State.
 exact (runtime_node_meaning_retained_invariant names levels original current node value
   (constructed_state_invariant _ _ _ State)).
Qed.
End AguaLRuntimeLevelConstruction.
Print Assumptions
  AguaLRuntimeLevelConstruction.runtime_allocate_meaning
  AguaLRuntimeLevelConstruction.runtime_allocate_meaning_invariant
  AguaLRuntimeLevelConstruction.runtime_node_meaning_retained_invariant
  AguaLRuntimeLevelConstruction.runtime_node_meaning_retained.
