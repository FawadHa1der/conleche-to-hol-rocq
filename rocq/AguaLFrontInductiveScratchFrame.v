(** Inductive parsing uses only temporary arrays 70 and 71. The physical
    name, level, expression and literal stores survive those scratch writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
 AguaLArenaMemoLayout AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameLevelState
 AguaLFrontTableFrame AguaLFrontNonExprFrame AguaLWordStoreFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
 AguaLArenaMemoLayout AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameLevelState
 AguaLFrontTableFrame AguaLFrontNonExprFrame AguaLWordStoreFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveScratchFrame.
Definition InductiveScratchArray a:=In a[70;71]%nat.
Definition InductiveScratchFrame m final:=WordStoreFrame [70;71]%nat m final.
Lemma inductive_scratch_arrays m final:InductiveScratchFrame m final->forall a,~InductiveScratchArray(arr a)->words final a=words m a.
Proof. intros Frame;exact(word_store_arrays _ _ _ Frame). Qed.
Lemma inductive_scratch_sizes m final:InductiveScratchFrame m final->forall a,List.length(words final a)=List.length(words m a).
Proof. intros Frame;exact(word_store_sizes _ _ _ Frame). Qed.
Theorem inductive_scratch_frame_control m final:InductiveScratchFrame m final->forall i,
 readWord final(tier0 1)i=readWord m(tier0 1)i.
Proof. intros Frame i;unfold readWord;rewrite(inductive_scratch_arrays _ _ Frame)by(unfold InductiveScratchArray;simpl;intuition discriminate);reflexivity. Qed.
Theorem inductive_scratch_store_frame c m final:InductiveScratchFrame m final->StoreReadFrame(constructorSchema c)m final.
Proof.
 intro Frame;constructor.
 - apply(inductive_scratch_sizes _ _ Frame).
 - apply inductive_scratch_frame_control;exact Frame.
 - apply inductive_scratch_frame_control;exact Frame.
 - intros t _;unfold count;apply inductive_scratch_frame_control;exact Frame.
 - intro t;split;apply(inductive_scratch_arrays _ _ Frame);destruct c;
   unfold InductiveScratchArray;cbn[arr tierA constructorSchema recordArray slotArray];simpl;intuition discriminate.
Qed.
Theorem inductive_scratch_table_frame array counter sparse stamp m final:
 ~InductiveScratchArray array->~InductiveScratchArray sparse->InductiveScratchFrame m final->
 FrontTableFrame array counter(MemoSchema sparse stamp)m final.
Proof.
 intros Dense Sparse Frame;constructor.
 - apply(inductive_scratch_arrays _ _ Frame);exact Dense.
 - apply inductive_scratch_frame_control;exact Frame.
 - split;[apply(inductive_scratch_arrays _ _ Frame);exact Sparse|split].
   + apply inductive_scratch_frame_control;exact Frame.
   + apply(inductive_scratch_sizes _ _ Frame).
Qed.
Theorem inductive_scratch_nonexpr_frame m final:InductiveScratchFrame m final->NonExprFrame m final.
Proof.
 intro Frame;constructor.
 - intros c _;apply inductive_scratch_store_frame;exact Frame.
 - intros a Which;apply(inductive_scratch_arrays _ _ Frame);unfold InductiveScratchArray;
   destruct Which as[H|[H|[H|[H|H]]]];rewrite H;simpl;intuition discriminate.
 - unfold poolTop;apply inductive_scratch_frame_control;exact Frame.
 - apply inductive_scratch_table_frame;try exact Frame;unfold InductiveScratchArray;simpl;intuition discriminate.
Qed.
Theorem inductive_scratch_shared_state names levels m final:InductiveScratchFrame m final->
 NameLevelState names levels m->NameLevelState names levels final.
Proof.
 intros Frame State;eapply(name_level_state_read_frame names levels m final).
 - intro c;apply inductive_scratch_store_frame;exact Frame.
 - apply(inductive_scratch_arrays _ _ Frame);unfold InductiveScratchArray;simpl;intuition discriminate.
 - apply(inductive_scratch_arrays _ _ Frame);unfold InductiveScratchArray;simpl;intuition discriminate.
 - intro t;apply(inductive_scratch_arrays _ _ Frame);unfold InductiveScratchArray;cbn[arr tierA];simpl;intuition discriminate.
 - intro t;apply(inductive_scratch_arrays _ _ Frame);unfold InductiveScratchArray;cbn[arr tierA];simpl;intuition discriminate.
 - intro t;apply(inductive_scratch_arrays _ _ Frame);unfold InductiveScratchArray;cbn[arr tierA];simpl;intuition discriminate.
 - exact State.
Qed.
End AguaLFrontInductiveScratchFrame.
Print Assumptions AguaLFrontInductiveScratchFrame.inductive_scratch_nonexpr_frame.
Print Assumptions AguaLFrontInductiveScratchFrame.inductive_scratch_shared_state.
