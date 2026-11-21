(** Name string slice bounds survive every numeric-name/level constructor
    and source-ID publication, using their actual disjoint reads. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaNamePoolBounded
 AguaLArenaStoreReadFrame AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLFrontIdFrame.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaNamePoolBounded
 AguaLArenaStoreReadFrame AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLFrontIdFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNamePoolReadFrame.
Theorem name_pool_read_frame m final:StoreReadFrame(constructorSchema CStr)m final->poolTop final=poolTop m->
 NamePoolBounded m->NamePoolBounded final.
Proof.
 intros Frame Top Bounds t i Tier Index;rewrite(read_frame_count _ _ _ Frame t Tier)in Index.
 rewrite !(read_framed_field _ m final t i _ Frame),Top;exact(Bounds t i Tier Index).
Qed.
Theorem extra_name_pool_bound c col m final:c<>CStr->col<>35%nat->col<>36%nat->
 ExtraConstructorFrame c col m final->NamePoolBounded m->NamePoolBounded final.
Proof.
 intros Different Record Slot Frame;apply name_pool_read_frame.
 - apply extra_store_read_frame with(c:=c)(col:=col);assumption.
 - unfold poolTop;apply(extra_control _ _ _ _ Frame);destruct c;discriminate.
Qed.
Theorem id_name_pool_bound m final:FrontIdFrame m final->NamePoolBounded m->NamePoolBounded final.
Proof.
 intro Frame;apply name_pool_read_frame.
 - exact(front_id_store_frame CStr m final Frame).
 - unfold poolTop;apply(front_id_control _ _ Frame);unfold FrontIdCounter;cbn[In];intuition discriminate.
Qed.
End AguaLFrontNamePoolReadFrame.
Print Assumptions AguaLFrontNamePoolReadFrame.extra_name_pool_bound.
Print Assumptions AguaLFrontNamePoolReadFrame.id_name_pool_bound.
