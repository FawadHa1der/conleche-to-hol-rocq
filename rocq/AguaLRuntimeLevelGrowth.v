(** A compositional physical growth condition for temporary level routines.
    It retains both the complete original stores and every earlier finite
    runtime level meaning, while deriving fresh records from actual lh_mk. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLArenaNameLevelState AguaLArenaNameLevelInvariant
 AguaLTemporaryLevelCode AguaLTemporaryLevelMemory AguaLTemporaryLevelRecord AguaLTemporaryLevelStores
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLArenaNameLevelState AguaLArenaNameLevelInvariant
 AguaLTemporaryLevelCode AguaLTemporaryLevelMemory AguaLTemporaryLevelRecord AguaLTemporaryLevelStores
 AguaLRuntimeLevelMeaning AguaLRuntimeLevelFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLRuntimeLevelGrowth.
Record RuntimeLevelGrowth original current:Prop:={
 runtime_growth_frame:TemporaryLevelFrame original current;
 runtime_growth_counter:U(readWord original(tier0 1)(W 192))<=U(readWord current(tier0 1)(W 192));
 runtime_growth_prefix:TemporaryLevelPrefix original current(readWord original(tier0 1)(W 192))
}.
Theorem runtime_growth_refl m:RuntimeLevelGrowth m m.
Proof. constructor;[constructor;[apply word_store_refl|intros;reflexivity]|lia|exact(fun _ _=>eq_refl)]. Qed.
Theorem runtime_growth_trans original middle current:
 RuntimeLevelGrowth original middle->RuntimeLevelGrowth middle current->RuntimeLevelGrowth original current.
Proof.
 intros[A C P][B D Q];constructor.
 - eapply temporary_level_frame_trans;eassumption.
 - lia.
 - eapply temporary_level_prefix_trans;[exact C|exact P|exact Q].
Qed.
Theorem runtime_growth_shared_invariant names levels original current:
 NameLevelInvariant names levels original->RuntimeLevelGrowth original current->NameLevelInvariant names levels current.
Proof. intros State Growth;eapply temporary_level_shared_state_invariant;[exact(runtime_growth_frame _ _ Growth)|exact State]. Qed.
Theorem runtime_growth_read_invariant names levels original current:
 NameLevelInvariant names levels original->RuntimeLevelGrowth original current->
 forall handle value,RuntimeLevelRead levels original handle value->RuntimeLevelRead levels current handle value.
Proof.
 intros State[Frame Counter Prefix];eapply runtime_level_read_retained_invariant;eassumption.
Qed.
Theorem runtime_growth_allocate p fuel s tag left right returned final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->
 invoke p(exec p fuel)"lh_mk"[tag;left;right]s=Ok(returned,final)->
 locals final=locals s/\RuntimeLevelGrowth(heap s)(heap final)/\
 exists handle,returned=[handle]/\TemporaryLevelRecord(heap final)handle tag left right.
Proof.
 intros Lookup Run.
 destruct(temporary_level_allocated p fuel s tag left right returned final Lookup Run)
 as[Locals[Frame[Prefix[Count Record]]]].
 split;[exact Locals|split;[constructor;[exact Frame|lia|exact Prefix]|exact Record]].
Qed.

(** The constructed-state interface for existing callers. *)
Theorem runtime_growth_shared names levels original current:
 NameLevelState names levels original->RuntimeLevelGrowth original current->NameLevelState names levels current.
Proof.
 intros State Growth.
 exact (temporary_level_shared_state _ _ _ _ (runtime_growth_frame _ _ Growth) State).
Qed.

Theorem runtime_growth_read names levels original current:
 NameLevelState names levels original->RuntimeLevelGrowth original current->
 forall handle value,RuntimeLevelRead levels original handle value->RuntimeLevelRead levels current handle value.
Proof.
 intros State.
 exact (runtime_growth_read_invariant names levels original current
   (constructed_state_invariant _ _ _ State)).
Qed.
End AguaLRuntimeLevelGrowth.
Print Assumptions
  AguaLRuntimeLevelGrowth.runtime_growth_allocate
  AguaLRuntimeLevelGrowth.runtime_growth_read
  AguaLRuntimeLevelGrowth.runtime_growth_shared_invariant
  AguaLRuntimeLevelGrowth.runtime_growth_shared
  AguaLRuntimeLevelGrowth.runtime_growth_read_invariant.
