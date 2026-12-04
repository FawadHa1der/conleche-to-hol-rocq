(** Source-only F2 pool facts derived from an actual numeric constructor
    frame. This preserves both pool arrays, PT0, frontiers, sizes and valid
    slices. It does not claim raw scratch numeric record/slot byte identity. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaSlots AguaLArenaProtectedMemory AguaLArenaProtectedObservations
 AguaLArenaPool AguaLArenaPoolGrow0.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaSlots AguaLArenaProtectedMemory AguaLArenaProtectedObservations
 AguaLArenaPool AguaLArenaPoolGrow0.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPersistentNumberPoolFrame.
Local Opaque word byte U W poolIndex poolTier.

Theorem number_constructor_pool_arrays m final:ConstructorFrame CNum m final ->
 words final(tier0 0)=words m(tier0 0) /\
 words final(Tiered 0 true)=words m(Tiered 0 true) /\
 words final(tier0 62)=words m(tier0 62).
Proof.
 intro Frame;repeat split;apply(frame_arrays _ _ _ _ _ Frame);discriminate.
Qed.
Theorem number_constructor_pool_frontiers m final:ConstructorFrame CNum m final ->
 poolTop final=poolTop m /\ poolSavedTop final=poolSavedTop m.
Proof.
 intro Frame;split;[apply(protected_pool_top CNum m final Frame)|].
 unfold poolSavedTop,readWord.
 rewrite(proj2(proj2(number_constructor_pool_arrays m final Frame)));reflexivity.
Qed.
Theorem number_constructor_pool_keep m final:ConstructorFrame CNum m final -> PoolSlKeep m final.
Proof.
 intro Frame;destruct(number_constructor_pool_arrays m final Frame)as[Low[High SavedArray]].
 destruct(number_constructor_pool_frontiers m final Frame)as[Top Saved].
 apply slkeep_pool_frame;assumption.
Qed.
Theorem number_constructor_pool_ok m final:ConstructorFrame CNum m final -> PoolOK m -> PoolOK final.
Proof.
 intros Frame Pool;destruct(number_constructor_pool_arrays m final Frame)as[Low[High SavedArray]].
 destruct(number_constructor_pool_frontiers m final Frame)as[Top Saved].
 pose proof(frame_sizes _ _ _ _ _ Frame)as Sizes.
 unfold PoolOK,poolCapacity;rewrite Low,High,Top,Saved,!Sizes;exact Pool.
Qed.

End AguaLArenaPersistentNumberPoolFrame.
Print Assumptions AguaLArenaPersistentNumberPoolFrame.number_constructor_pool_arrays.
Print Assumptions AguaLArenaPersistentNumberPoolFrame.number_constructor_pool_frontiers.
Print Assumptions AguaLArenaPersistentNumberPoolFrame.number_constructor_pool_keep.
Print Assumptions AguaLArenaPersistentNumberPoolFrame.number_constructor_pool_ok.
