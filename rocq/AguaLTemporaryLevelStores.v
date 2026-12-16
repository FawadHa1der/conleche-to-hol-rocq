(** Temporary level writes preserve the complete existing name and level
    stores. Their sole control write is outside every constructor counter. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaLevelPhysical
 AguaLWordStoreFrame AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLInvariantFrames AguaLTemporaryLevelMemory.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaLevelPhysical
 AguaLWordStoreFrame AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLInvariantFrames AguaLTemporaryLevelMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTemporaryLevelStores.
Theorem temporary_level_array m final array:TemporaryLevelFrame m final->arr array<>1%nat->arr array<>192%nat->words final array=words m array.
Proof. intros Frame One Temp;apply(word_store_arrays _ _ _(temporary_level_arrays _ _ Frame));simpl;intuition. Qed.
Theorem temporary_level_store_frame m final c:TemporaryLevelFrame m final->StoreReadFrame(constructorSchema c)m final.
Proof.
 intro Frame;constructor.
 - exact(word_store_sizes _ _ _(temporary_level_arrays _ _ Frame)(tier0 1)).
 - apply(temporary_level_control _ _ Frame);discriminate.
 - apply(temporary_level_control _ _ Frame);discriminate.
 - intros t Bound;unfold count;apply(temporary_level_control _ _ Frame).
   destruct(tier_word_cases t Bound)as[Same|Same];subst t;destruct c;vm_compute;discriminate.
 - intro t;split;apply temporary_level_array;try exact Frame;destruct c;discriminate.
Qed.
Theorem temporary_level_shared_state_invariant names levels m final:
 TemporaryLevelFrame m final->NameLevelInvariant names levels m->NameLevelInvariant names levels final.
Proof.
 intros Frame State;eapply invariant_read_frame.
 - intro c;apply temporary_level_store_frame;exact Frame.
 - apply temporary_level_array;try exact Frame;discriminate.
 - apply temporary_level_array;try exact Frame;discriminate.
 - intro t;apply temporary_level_array;try exact Frame;discriminate.
 - intro t;apply temporary_level_array;try exact Frame;discriminate.
 - intro t;apply temporary_level_array;try exact Frame;discriminate.
 - exact State.
Qed.

(** The constructed-state interface for existing callers. *)
Theorem temporary_level_shared_state names levels m final:
 TemporaryLevelFrame m final->NameLevelState names levels m->NameLevelState names levels final.
Proof.
 intros Frame State.
 pose proof (temporary_level_shared_state_invariant names levels m final Frame
   (constructed_state_invariant _ _ _ State)) as After.
 constructor.
 - exact (invariant_names _ _ _ After).
 - exact (invariant_levels _ _ _ After).
 - exact (state_constructed _ _ _ State).
Qed.
End AguaLTemporaryLevelStores.
Print Assumptions
  AguaLTemporaryLevelStores.temporary_level_shared_state
  AguaLTemporaryLevelStores.temporary_level_shared_state_invariant.
