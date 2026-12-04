(** Source-only F3 pool facts derived from an actual anonymous constructor
    frame. This preserves both pool arrays, PT0, frontiers, sizes and valid
    slices. It does not claim raw scratch anonymous record/slot byte identity. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaSlots AguaLArenaProtectedMemory AguaLArenaProtectedObservations
 AguaLArenaPool AguaLArenaPoolGrow0.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaSlots AguaLArenaProtectedMemory AguaLArenaProtectedObservations
 AguaLArenaPool AguaLArenaPoolGrow0.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPersistentAnonPoolFrame.
Local Opaque word byte U W poolIndex poolTier.

Theorem anon_constructor_pool_arrays m final:ConstructorFrame CAnon m final ->
 words final(tier0 0)=words m(tier0 0) /\
 words final(Tiered 0 true)=words m(Tiered 0 true) /\
 words final(tier0 62)=words m(tier0 62).
Proof.
 intro Frame;repeat split;apply(frame_arrays _ _ _ _ _ Frame);discriminate.
Qed.
Theorem anon_constructor_pool_frontiers m final:ConstructorFrame CAnon m final ->
 poolTop final=poolTop m /\ poolSavedTop final=poolSavedTop m.
Proof.
 intro Frame;split;[apply(protected_pool_top CAnon m final Frame)|].
 unfold poolSavedTop,readWord.
 rewrite(proj2(proj2(anon_constructor_pool_arrays m final Frame)));reflexivity.
Qed.
Theorem anon_constructor_pool_keep m final:ConstructorFrame CAnon m final -> PoolSlKeep m final.
Proof.
 intro Frame;destruct(anon_constructor_pool_arrays m final Frame)as[Low[High SavedArray]].
 destruct(anon_constructor_pool_frontiers m final Frame)as[Top Saved].
 apply slkeep_pool_frame;assumption.
Qed.
Theorem anon_constructor_pool_ok m final:ConstructorFrame CAnon m final -> PoolOK m -> PoolOK final.
Proof.
 intros Frame Pool;destruct(anon_constructor_pool_arrays m final Frame)as[Low[High SavedArray]].
 destruct(anon_constructor_pool_frontiers m final Frame)as[Top Saved].
 pose proof(frame_sizes _ _ _ _ _ Frame)as Sizes.
 unfold PoolOK,poolCapacity;rewrite Low,High,Top,Saved,!Sizes;exact Pool.
Qed.

End AguaLArenaPersistentAnonPoolFrame.
Print Assumptions AguaLArenaPersistentAnonPoolFrame.anon_constructor_pool_arrays.
Print Assumptions AguaLArenaPersistentAnonPoolFrame.anon_constructor_pool_frontiers.
Print Assumptions AguaLArenaPersistentAnonPoolFrame.anon_constructor_pool_keep.
Print Assumptions AguaLArenaPersistentAnonPoolFrame.anon_constructor_pool_ok.
