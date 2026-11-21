(** Declaration rows and their level-parameter vector occupy arrays 67 and
    68. Writes there preserve all actual arena stores and source-ID tables. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
 AguaLArenaMemoLayout AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameLevelState
 AguaLFrontTableFrame AguaLFrontNonExprFrame AguaLFrontDeclPushCode AguaLFrontDeclPushFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
 AguaLArenaMemoLayout AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameLevelState
 AguaLFrontTableFrame AguaLFrontNonExprFrame AguaLFrontDeclPushCode AguaLFrontDeclPushFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclMemoryFrame.
Definition DeclStorageArray a:=In a[67;68]%nat.
Record DeclWriteFrame m final:Prop:={
 decl_arrays:forall a,~DeclStorageArray(arr a)->words final a=words m a;
 decl_sizes:forall a,List.length(words final a)=List.length(words m a)
}.
Theorem decl_push_frame m count kind name ps pc ty value hint height:
 DeclWriteFrame m(declPushMemory m count kind name ps pc ty value hint height).
Proof.
 constructor;[intros a Other;apply decl_push_other;intro Same;subst a;apply Other;left;reflexivity|intro a;apply decl_push_sizes].
Qed.
Theorem decl_frame_control m final:DeclWriteFrame m final->forall i,
 readWord final(tier0 1)i=readWord m(tier0 1)i.
Proof. intros Frame i;unfold readWord;rewrite(decl_arrays _ _ Frame)by(unfold DeclStorageArray;simpl;intuition discriminate);reflexivity. Qed.
Theorem decl_store_frame c m final:DeclWriteFrame m final->StoreReadFrame(constructorSchema c)m final.
Proof.
 intro Frame;constructor.
 - apply(decl_sizes _ _ Frame).
 - apply decl_frame_control;exact Frame.
 - apply decl_frame_control;exact Frame.
 - intros t _;unfold count;apply decl_frame_control;exact Frame.
 - intro t;split;apply(decl_arrays _ _ Frame);destruct c;
   unfold DeclStorageArray;cbn[arr tierA constructorSchema recordArray slotArray];simpl;intuition discriminate.
Qed.
Theorem decl_table_frame array counter sparse stamp m final:
 ~DeclStorageArray array->~DeclStorageArray sparse->DeclWriteFrame m final->
 FrontTableFrame array counter(MemoSchema sparse stamp)m final.
Proof.
 intros Dense Sparse Frame;constructor.
 - apply(decl_arrays _ _ Frame);exact Dense.
 - apply decl_frame_control;exact Frame.
 - split;[apply(decl_arrays _ _ Frame);exact Sparse|split].
   + apply decl_frame_control;exact Frame.
   + apply(decl_sizes _ _ Frame).
Qed.
Theorem decl_nonexpr_frame m final:DeclWriteFrame m final->NonExprFrame m final.
Proof.
 intro Frame;constructor.
 - intros c _;apply decl_store_frame;exact Frame.
 - intros a Which;apply(decl_arrays _ _ Frame);unfold DeclStorageArray;
   destruct Which as[H|[H|[H|[H|H]]]];rewrite H;simpl;intuition discriminate.
 - unfold poolTop;apply decl_frame_control;exact Frame.
 - apply decl_table_frame;try exact Frame;unfold DeclStorageArray;simpl;intuition discriminate.
Qed.
Theorem decl_shared_state names levels m final:DeclWriteFrame m final->
 NameLevelState names levels m->NameLevelState names levels final.
Proof.
 intros Frame State;eapply(name_level_state_read_frame names levels m final).
 - intro c;apply decl_store_frame;exact Frame.
 - apply(decl_arrays _ _ Frame);unfold DeclStorageArray;simpl;intuition discriminate.
 - apply(decl_arrays _ _ Frame);unfold DeclStorageArray;simpl;intuition discriminate.
 - intro t;apply(decl_arrays _ _ Frame);unfold DeclStorageArray;cbn[arr tierA];simpl;intuition discriminate.
 - intro t;apply(decl_arrays _ _ Frame);unfold DeclStorageArray;cbn[arr tierA];simpl;intuition discriminate.
 - intro t;apply(decl_arrays _ _ Frame);unfold DeclStorageArray;cbn[arr tierA];simpl;intuition discriminate.
 - exact State.
Qed.
End AguaLFrontDeclMemoryFrame.
Print Assumptions AguaLFrontDeclMemoryFrame.decl_nonexpr_frame.
Print Assumptions AguaLFrontDeclMemoryFrame.decl_shared_state.
