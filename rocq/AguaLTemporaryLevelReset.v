(** Actual temporary-level reset preserves every persistent name/level
    store. Existing arena levels remain readable without assuming that
    earlier temporary nodes survive the reset. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLWordStoreFrame AguaLArenaNameLevelState AguaLArenaNameLevelInvariant
 AguaLFrontLevelMeaning AguaLRuntimeLevelMeaning AguaLTemporaryLevelMemory AguaLTemporaryLevelStores.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLWordStoreFrame AguaLArenaNameLevelState AguaLArenaNameLevelInvariant
 AguaLFrontLevelMeaning AguaLRuntimeLevelMeaning AguaLTemporaryLevelMemory AguaLTemporaryLevelStores.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTemporaryLevelReset.
Definition temporaryLevelReset m:=set64 m(tier0 1)(W 192)(W 0).
Theorem temporary_level_reset_frame m:TemporaryLevelFrame m(temporaryLevelReset m).
Proof.
 constructor.
 - unfold temporaryLevelReset;apply word_store_write;simpl;auto.
 - intros index Other;unfold temporaryLevelReset;rewrite read_word_set64_index by congruence;reflexivity.
Qed.
Theorem temporary_level_frame_word original current array index:
 TemporaryLevelFrame original current->~In array[1;192]%nat->
 readWord current(tier0 array)index=readWord original(tier0 array)index.
Proof.
 intros Frame Other;unfold readWord;rewrite(word_store_arrays _ _ _(temporary_level_arrays _ _ Frame)(tier0 array)Other);reflexivity.
Qed.
Theorem temporary_level_reset_shared_invariant names levels m:
 NameLevelInvariant names levels m->NameLevelInvariant names levels(temporaryLevelReset m).
Proof. apply temporary_level_shared_state_invariant;apply temporary_level_reset_frame. Qed.
Theorem temporary_level_reset_front_invariant names levels m handle value:
 NameLevelInvariant names levels m->FrontLevelMeaning levels m handle value->RuntimeLevelRead levels(temporaryLevelReset m)handle value.
Proof.
 intros State Read;apply runtime_level_from_front.
 eapply front_level_meaning_names.
 - exact(invariant_names _ _ _ State).
 - exact(invariant_names _ _ _(temporary_level_reset_shared_invariant _ _ _ State)).
 - exact(fun _ _ H=>H).
 - exact Read.
Qed.
Theorem temporary_level_reset_step p k tail s signal final:
 step p k(Seq(St64 1(Const(W 192))(Const(W 0)))tail)s=Ok(signal,final)->
 bound(W 192)(words(heap s)(tier0 1))=true/\step p k tail(setHeap s(temporaryLevelReset(heap s)))=Ok(signal,final).
Proof.
 intro Run;cbn[step evalE bind]in Run.
 destruct(bound(W 192)(words(heap s)(tier0 1)))eqn:Bound;cbn[bind]in Run;[split;[reflexivity|exact Run]|discriminate Run].
Qed.
Theorem temporary_level_reset_counter m:
 bound(W 192)(words m(tier0 1))=true->readWord(temporaryLevelReset m)(tier0 1)(W 192)=W 0.
Proof. intro Bound;unfold temporaryLevelReset;apply read_word_here;exact Bound. Qed.

(** The constructed-state interface for existing callers. *)
Theorem temporary_level_reset_shared names levels m:
 NameLevelState names levels m->NameLevelState names levels(temporaryLevelReset m).
Proof.
 apply temporary_level_shared_state; apply temporary_level_reset_frame.
Qed.

Theorem temporary_level_reset_front names levels m handle value:
 NameLevelState names levels m->FrontLevelMeaning levels m handle value->RuntimeLevelRead levels(temporaryLevelReset m)handle value.
Proof.
 intros State.
 exact (temporary_level_reset_front_invariant names levels m handle value
   (constructed_state_invariant _ _ _ State)).
Qed.
End AguaLTemporaryLevelReset.
Print Assumptions
  AguaLTemporaryLevelReset.temporary_level_reset_front
  AguaLTemporaryLevelReset.temporary_level_reset_step
  AguaLTemporaryLevelReset.temporary_level_reset_shared_invariant
  AguaLTemporaryLevelReset.temporary_level_reset_shared
  AguaLTemporaryLevelReset.temporary_level_reset_front_invariant.
