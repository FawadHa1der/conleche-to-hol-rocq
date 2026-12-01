(** Writes outside the low arena arrays preserve every frontend store.
    The actual reserved-pin vector occupies array 128. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
 AguaLArenaMemoLayout AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameLevelState
 AguaLFrontTableFrame AguaLFrontNonExprFrame AguaLWordStoreFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
 AguaLArenaMemoLayout AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameLevelState
 AguaLFrontTableFrame AguaLFrontNonExprFrame AguaLWordStoreFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLowArrayFrame.
Definition LowArrayFrame m final:=forall a,(arr a<128)%nat->words final a=words m a.
Theorem pin_store_low_arrays m index value:LowArrayFrame m(set64 m(tier0 128)index value).
Proof.
 intros a Low;apply(word_store_arrays _ _ _(word_store_write [128%nat]m 128 index value ltac:(simpl;auto))).
 simpl;intros[Same|Impossible];[rewrite <-Same in Low;lia|exact Impossible].
Qed.
Theorem low_array_control m final:LowArrayFrame m final->forall i,readWord final(tier0 1)i=readWord m(tier0 1)i.
Proof. intros Frame i;unfold readWord;rewrite(Frame(tier0 1))by (cbn[arr tier0];lia);reflexivity. Qed.
Theorem low_array_store c m final:LowArrayFrame m final->StoreReadFrame(constructorSchema c)m final.
Proof.
 intro Frame;constructor.
 - rewrite(Frame(tier0 1))by (cbn[arr tier0];lia);reflexivity.
 - apply low_array_control;exact Frame.
 - apply low_array_control;exact Frame.
 - intros t _;unfold count;apply low_array_control;exact Frame.
 - intro t;split;apply Frame;destruct c;cbn[arr tierA constructorSchema recordArray slotArray];lia.
Qed.
Theorem low_array_table array counter sparse stamp m final:
 (array<128)%nat->(sparse<128)%nat->LowArrayFrame m final->
 FrontTableFrame array counter(MemoSchema sparse stamp)m final.
Proof.
 intros Dense Sparse Frame;constructor.
 - apply Frame;exact Dense.
 - apply low_array_control;exact Frame.
 - split;[apply Frame;exact Sparse|split].
   + apply low_array_control;exact Frame.
   + rewrite(Frame(tier0 1))by (cbn[arr tier0];lia);reflexivity.
Qed.
Theorem low_array_nonexpr m final:LowArrayFrame m final->NonExprFrame m final.
Proof.
 intro Frame;constructor.
 - intros c _;apply low_array_store;exact Frame.
 - intros a Which;apply Frame;destruct Which as[->|[->|[->|[->| ->]]]];lia.
 - unfold poolTop;apply low_array_control;exact Frame.
 - apply low_array_table;try exact Frame;lia.
Qed.
Theorem low_array_shared names levels m final:LowArrayFrame m final->NameLevelState names levels m->NameLevelState names levels final.
Proof.
 intros Frame State;eapply(name_level_state_read_frame names levels m final).
 - intro c;apply low_array_store;exact Frame.
 - apply Frame;cbn[arr tier0 tierA];lia.
 - apply Frame;cbn[arr tier0 tierA];lia.
 - intro t;apply Frame;cbn[arr tier0 tierA];lia.
 - intro t;apply Frame;cbn[arr tier0 tierA];lia.
 - intro t;apply Frame;cbn[arr tier0 tierA];lia.
 - exact State.
Qed.
End AguaLFrontLowArrayFrame.
Print Assumptions AguaLFrontLowArrayFrame.low_array_shared.
