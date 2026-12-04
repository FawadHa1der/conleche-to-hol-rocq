(** Source-only pool observations derived from the actual string constructor
    frame. Both pool arrays, both frontiers and all array sizes are preserved.
    This is not a raw scratch string-record or slot-array byte frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaSlots AguaLArenaProtectedMemory AguaLArenaProtectedObservations
 AguaLArenaPool AguaLArenaPoolGrow0 AguaLArenaNameLiveSliceFrame AguaLTypedNameStringQuery.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaSlots AguaLArenaProtectedMemory AguaLArenaProtectedObservations
 AguaLArenaPool AguaLArenaPoolGrow0 AguaLArenaNameLiveSliceFrame AguaLTypedNameStringQuery.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPersistentStringPoolFrame.
Local Opaque word byte U W poolIndex poolTier.

Theorem string_constructor_pool_arrays m final:ConstructorFrame CStr m final->
 words final(tier0 0)=words m(tier0 0) /\
 words final(Tiered 0 true)=words m(Tiered 0 true) /\
 words final(tier0 62)=words m(tier0 62).
Proof.
 intro Frame;repeat split;apply(frame_arrays _ _ _ _ _ Frame);discriminate.
Qed.
Theorem string_constructor_pool_frontiers m final:ConstructorFrame CStr m final->
 poolTop final=poolTop m /\ poolSavedTop final=poolSavedTop m.
Proof.
 intro Frame;split;[apply(protected_pool_top CStr m final Frame)|].
 unfold poolSavedTop,readWord.
 rewrite(proj2(proj2(string_constructor_pool_arrays m final Frame)));reflexivity.
Qed.
Theorem string_constructor_pool_keep m final:ConstructorFrame CStr m final->PoolSlKeep m final.
Proof.
 intro Frame;destruct(string_constructor_pool_arrays m final Frame)as[Low[High SavedArray]].
 destruct(string_constructor_pool_frontiers m final Frame)as[Top Saved].
 apply slkeep_pool_frame;assumption.
Qed.
Theorem string_constructor_pool_ok m final:ConstructorFrame CStr m final->PoolOK m->PoolOK final.
Proof.
 intros Frame Pool;destruct(string_constructor_pool_arrays m final Frame)as[Low[High SavedArray]].
 destruct(string_constructor_pool_frontiers m final Frame)as[Top Saved].
 pose proof(frame_sizes _ _ _ _ _ Frame)as Sizes.
 unfold PoolOK,poolCapacity;rewrite Low,High,Top,Saved,!Sizes;exact Pool.
Qed.
Theorem string_constructor_query m final offset length payload:
 ConstructorFrame CStr m final->PoolOK m->StringQuery m offset length payload->
 StringQuery final offset length payload.
Proof.
 intros Frame Pool Query;eapply slkeep_string_query;
 [exact Pool|apply string_constructor_pool_keep;exact Frame|exact Query].
Qed.

End AguaLArenaPersistentStringPoolFrame.
Print Assumptions AguaLArenaPersistentStringPoolFrame.string_constructor_pool_keep.
Print Assumptions AguaLArenaPersistentStringPoolFrame.string_constructor_pool_ok.
Print Assumptions AguaLArenaPersistentStringPoolFrame.string_constructor_query.
