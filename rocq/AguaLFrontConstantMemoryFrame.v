(** Constant record and metadata writes preserve the full source expression table and
    the concrete shared name/level arena needed to read the constant's children. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame
 AguaLArenaNameLevelState AguaLFrontTableFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaMemoLayout
 AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame
 AguaLArenaNameLevelState AguaLFrontTableFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontConstantMemoryFrame.
Theorem constant_extra_expr_table m mf:ExtraConstructorFrame CConst 60 m mf->FrontTableFrame 66(W 72)(MemoSchema 74(W 68))m mf.
Proof.
 intro Frame;constructor.
 - apply(extra_arrays _ _ _ _ Frame);discriminate.
 - apply(extra_control _ _ _ _ Frame);discriminate.
 - split;[apply(extra_arrays _ _ _ _ Frame);discriminate|];split;
   [apply(extra_control _ _ _ _ Frame);discriminate|exact(extra_control_size _ _ _ _ Frame)].
Qed.
Theorem constant_extra_name_level_state names levels m mf:ExtraConstructorFrame CConst 60 m mf->
 NameLevelState names levels m->NameLevelState names levels mf.
Proof.
 intros Frame[Names[Zero[Succ[Max[IMax Param]]]]Built].
 assert(Frames:forall c,c<>CConst->StoreReadFrame(constructorSchema c)m mf).
 { intros c Different;apply extra_store_read_frame with(c:=CConst)(col:=60%nat);
   [congruence|destruct c;discriminate|destruct c;discriminate|exact Frame]. }
 assert(Arrays:forall a,a<>60%nat->a<>18%nat->a<>19%nat->a<>1%nat->forall t,
 words mf(tierA a t)=words m(tierA a t)).
 { intros a C R S Ct t;apply(extra_arrays _ _ _ _ Frame);try assumption;intro E;apply(f_equal arr)in E;exact(Ct E). }
 constructor.
 - eapply name_stores_read_frame;[apply Frames;discriminate|apply Frames;discriminate|apply Frames;discriminate| | |exact Names].
   + exact(Arrays 0%nat ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)(W 0)).
   + exact(Arrays 0%nat ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)(W 1)).
 - split;[eapply read_framed_nullary_store;[apply Frames;discriminate|exact Zero]|].
   split;[eapply read_framed_word_column;[apply Frames;discriminate|intro t;apply Arrays;discriminate|exact Succ]|].
   split;[eapply read_framed_packed_column;[apply Frames;discriminate|intro t;apply Arrays;discriminate|exact Max]|].
   split;[eapply read_framed_packed_column;[apply Frames;discriminate|intro t;apply Arrays;discriminate|exact IMax]|].
   eapply read_framed_word_store;[apply Frames;discriminate|exact Param].
 - exact Built.
Qed.
End AguaLFrontConstantMemoryFrame.
Print Assumptions AguaLFrontConstantMemoryFrame.constant_extra_name_level_state.
