(** Triple constructor and metadata writes preserve the full source expression table and
    the concrete shared name/level arena needed to decode source names and levels. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame
 AguaLArenaNameLevelState AguaLFrontTableFrame AguaLArenaTripleExprLayout AguaLMetadataTripleReadFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame
 AguaLArenaNameLevelState AguaLFrontTableFrame AguaLArenaTripleExprLayout AguaLMetadataTripleReadFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTripleExtraFrame.
Theorem triple_extra_expr_table k m mf:ExtraConstructorFrame (tripleExprConstructor k) (tripleMetadataColumn k) m mf->FrontTableFrame 66(W 72)(MemoSchema 74(W 68))m mf.
Proof.
 intro Frame;constructor.
 - apply(extra_arrays _ _ _ _ Frame);destruct k;discriminate.
 - apply(extra_control _ _ _ _ Frame);destruct k;discriminate.
 - split;[apply(extra_arrays _ _ _ _ Frame);destruct k;discriminate|];split;
   [apply(extra_control _ _ _ _ Frame);destruct k;discriminate|exact(extra_control_size _ _ _ _ Frame)].
Qed.
Theorem triple_extra_name_level_state k names levels m mf:ExtraConstructorFrame (tripleExprConstructor k) (tripleMetadataColumn k) m mf->
 NameLevelState names levels m->NameLevelState names levels mf.
Proof.
 intros Frame[Names[Zero[Succ[Max[IMax Param]]]]Built].
 assert(Frames:forall c,c<>(tripleExprConstructor k)->StoreReadFrame(constructorSchema c)m mf).
 { intros c Different;apply extra_store_read_frame with(c:=(tripleExprConstructor k))(col:=(tripleMetadataColumn k));
   [congruence|destruct k;destruct c;discriminate|destruct k;destruct c;discriminate|exact Frame]. }
 assert(Arrays:forall a,a<>(tripleMetadataColumn k)->a<>recordArray(constructorSchema(tripleExprConstructor k))->a<>slotArray(constructorSchema(tripleExprConstructor k))->a<>1%nat->forall t,
 words mf(tierA a t)=words m(tierA a t)).
 { intros a C R S Ct t;apply(extra_arrays _ _ _ _ Frame);try assumption;intro E;apply(f_equal arr)in E;exact(Ct E). }
 constructor.
 - eapply name_stores_read_frame;[apply Frames;destruct k;discriminate|apply Frames;destruct k;discriminate|apply Frames;destruct k;discriminate| | |exact Names].
   + exact(Arrays 0%nat ltac:(destruct k;discriminate)ltac:(destruct k;discriminate)ltac:(destruct k;discriminate)ltac:(destruct k;discriminate)(W 0)).
   + exact(Arrays 0%nat ltac:(destruct k;discriminate)ltac:(destruct k;discriminate)ltac:(destruct k;discriminate)ltac:(destruct k;discriminate)(W 1)).
 - split;[eapply read_framed_nullary_store;[apply Frames;destruct k;discriminate|exact Zero]|].
   split;[eapply read_framed_word_column;[apply Frames;destruct k;discriminate|intro t;apply Arrays;destruct k;discriminate|exact Succ]|].
   split;[eapply read_framed_packed_column;[apply Frames;destruct k;discriminate|intro t;apply Arrays;destruct k;discriminate|exact Max]|].
   split;[eapply read_framed_packed_column;[apply Frames;destruct k;discriminate|intro t;apply Arrays;destruct k;discriminate|exact IMax]|].
   eapply read_framed_word_store;[apply Frames;destruct k;discriminate|exact Param].
 - exact Built.
Qed.
End AguaLFrontTripleExtraFrame.
Print Assumptions AguaLFrontTripleExtraFrame.triple_extra_name_level_state.
