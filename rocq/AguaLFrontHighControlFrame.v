(** Writes to high control cells retain the actual frontend resources,
    including the dense and sparse source-ID tables. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceFacts AguaLBceState AguaLArenaWriteRecord AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
 AguaLArenaMemoLayout AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameLevelState AguaLArenaLevelPhysical
 AguaLFrontTableFrame AguaLFrontNonExprFrame.
Import ListNotations X64Words AguaL AguaLBceFacts AguaLBceState AguaLArenaWriteRecord AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
 AguaLArenaMemoLayout AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameLevelState AguaLArenaLevelPhysical
 AguaLFrontTableFrame AguaLFrontNonExprFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHighControlFrame.
Record HighControlFrame m final:Prop:={
 high_control_arrays:forall a,a<>tier0 1->words final a=words m a;
 high_control_size:List.length(words final(tier0 1))=List.length(words m(tier0 1));
 high_control_low:forall i,U i<128->readWord final(tier0 1)i=readWord m(tier0 1)i
}.
Theorem high_control_write m index value:128<=U index->HighControlFrame m(set64 m(tier0 1)index value).
Proof.
 intro High;constructor.
 - intros a Other;apply words_set64_other;congruence.
 - apply size_set64.
 - intros i Low;apply read_word_set64_index;intro Same;subst index;lia.
Qed.
Theorem high_control_sizes m final:HighControlFrame m final->forall a,List.length(words final a)=List.length(words m a).
Proof.
 intros Frame a;destruct(tierEq a(tier0 1))eqn:Same.
 - apply tierEq_eq in Same;subst a;exact(high_control_size _ _ Frame).
 - rewrite(high_control_arrays _ _ Frame a);[reflexivity|intro Eq;subst a;discriminate].
Qed.
Theorem high_control_store c m final:HighControlFrame m final->StoreReadFrame(constructorSchema c)m final.
Proof.
 intro Frame;constructor.
 - exact(high_control_size _ _ Frame).
 - apply(high_control_low _ _ Frame);vm_compute;reflexivity.
 - apply(high_control_low _ _ Frame);vm_compute;reflexivity.
 - intros t Tier;destruct(tier_word_cases t Tier)as[->| ->];unfold count;
   destruct c;apply(high_control_low _ _ Frame);vm_compute;reflexivity.
 - intro t;split;apply(high_control_arrays _ _ Frame);intro Same;apply(f_equal arr)in Same;destruct c;discriminate.
Qed.
Theorem high_control_table array counter sparse stamp m final:
 array<>1%nat->sparse<>1%nat->U counter<128->U stamp<128->HighControlFrame m final->
 FrontTableFrame array counter(MemoSchema sparse stamp)m final.
Proof.
 intros Dense Sparse Counter Stamp Frame;constructor.
 - apply(high_control_arrays _ _ Frame);intro Same;apply(f_equal arr)in Same;exact(Dense Same).
 - exact(high_control_low _ _ Frame counter Counter).
 - split;[apply(high_control_arrays _ _ Frame);intro Same;apply(f_equal arr)in Same;exact(Sparse Same)|split].
   + exact(high_control_low _ _ Frame stamp Stamp).
   + exact(high_control_size _ _ Frame).
Qed.
Theorem high_control_nonexpr m final:HighControlFrame m final->NonExprFrame m final.
Proof.
 intro Frame;constructor.
 - intros c _;apply high_control_store;exact Frame.
 - intros a Which;apply(high_control_arrays _ _ Frame);intro Same;apply(f_equal arr)in Same;
   destruct Which as[H|[H|[H|[H|H]]]];rewrite H in Same;discriminate.
 - unfold poolTop;apply(high_control_low _ _ Frame);vm_compute;reflexivity.
 - apply high_control_table;try exact Frame;try discriminate;vm_compute;reflexivity.
Qed.
Theorem high_control_shared names levels m final:HighControlFrame m final->
 NameLevelState names levels m->NameLevelState names levels final.
Proof.
 intros Frame State;eapply(name_level_state_read_frame names levels m final).
 - intro c;apply high_control_store;exact Frame.
 - apply(high_control_arrays _ _ Frame);discriminate.
 - apply(high_control_arrays _ _ Frame);discriminate.
 - intro t;apply(high_control_arrays _ _ Frame);intro Same;apply(f_equal arr)in Same;discriminate.
 - intro t;apply(high_control_arrays _ _ Frame);intro Same;apply(f_equal arr)in Same;discriminate.
 - intro t;apply(high_control_arrays _ _ Frame);intro Same;apply(f_equal arr)in Same;discriminate.
 - exact State.
Qed.
End AguaLFrontHighControlFrame.
Print Assumptions AguaLFrontHighControlFrame.high_control_shared.
