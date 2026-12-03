(** Source-only successor: derive the graph frame of the actual CI allocator,
    parameter copy and eight field writes. Only CTL[129] and EREC can change.
    This frame is not asserted for install_header or value-guard interning. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLBceState.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLArenaWriteRecord.
From ConLeche Require Import AguaLArenaSchema.
From ConLeche Require Import AguaLArenaSchemas.
From ConLeche Require Import AguaLArenaSchemaArrays.
From ConLeche Require Import AguaLArenaStoreReadFrame.
From ConLeche Require Import AguaLArenaReadFrameStores.
From ConLeche Require Import AguaLArenaNameStores.
From ConLeche Require Import AguaLArenaNameLevelState.
From ConLeche Require Import AguaLArenaNameMemorySyntax.
From ConLeche Require Import AguaLArenaPool.
From ConLeche Require Import AguaLArenaPoolReadback.
From ConLeche Require Import AguaLArenaUniverseListGraph.
From ConLeche Require Import AguaLArenaUniverseListPhysical.
From ConLeche Require Import AguaLArenaExprObservation.
From ConLeche Require Import AguaLArenaExprReadFrame.
From ConLeche Require Import AguaLDlpCopy.
From ConLeche Require Import AguaLDlpCopyWords.
From ConLeche Require Import AguaLErecAlloc.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaLErecInitializedPool.
From ConLeche Require Import AguaLErecCiCode.
From ConLeche Require Import AguaLErecCiWrites.
From ConLeche Require Import AguaLErecCiPool.
Import ListNotations.
Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
 AguaLArenaReadFrameStores AguaLArenaNameStores AguaLArenaNameLevelState AguaLArenaNameMemorySyntax
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaExprObservation AguaLArenaExprReadFrame AguaLDlpCopy AguaLDlpCopyWords
 AguaLErecAlloc AguaLErecInitializedPool AguaLErecCiCode AguaLErecCiWrites.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecGraphFrame.
Record Frame before after:Prop:={
 control_size:List.length(words after(tier0 1))=List.length(words before(tier0 1));
 controls:forall index,W 129<>index->readWord after(tier0 1)index=readWord before(tier0 1)index;
 arrays:forall array,array<>tier0 1->array<>tier0 136->words after array=words before array
}.
Local Opaque U W add readWord set64.
Lemma frame_refl m:Frame m m.
Proof. constructor;intros;reflexivity. Qed.
Lemma frame_trans a b c:Frame a b->Frame b c->Frame a c.
Proof.
 intros First Second;constructor.
 - rewrite(control_size _ _ Second);exact(control_size _ _ First).
 - intros index Different;rewrite(controls _ _ Second index Different);apply(controls _ _ First);exact Different.
 - intros array OtherCtl OtherErec;rewrite(arrays _ _ Second array OtherCtl OtherErec);
   apply(arrays _ _ First);assumption.
Qed.
Lemma reserve m value:Frame m(set64 m(tier0 1)(W 129)value).
Proof.
 constructor;[apply size_set64|intros index Different;apply read_word_set64_index;exact Different|].
 intros array Different _;apply words_set64_other;exact Different.
Qed.
Lemma write m index value:Frame m(set64 m(tier0 136)index value).
Proof.
 constructor;[apply size_set64|intros;apply read_word_set64_other;discriminate|].
 intros array _ Different;apply words_set64_other;exact Different.
Qed.
Lemma allocation m base amount:Frame m(allocated m base amount).
Proof. unfold allocated;apply reserve. Qed.
Lemma copied values m base:Frame m(writeWords m base values).
Proof.
 revert m base;induction values as[|value rest IH];intros m base;[apply frame_refl|].
 cbn[writeWords];eapply frame_trans;[apply write|apply IH].
Qed.
Lemma constant m pointer index kind slice amount:Frame m(ciMemory m pointer index kind slice amount).
Proof.
 unfold ciMemory;repeat(eapply frame_trans;[|apply write]);apply frame_refl.
Qed.
Theorem invocation p fuel name allocName copyName index kind s values final:
 AguaLErecAllocMeaning.PoolSmall(heap s)->lookup p name=Some(ciFunction allocName copyName)->
 lookup p allocName=Some allocFunction->lookup p copyName=Some(copyFunction copyName)->
 invoke p(exec p fuel)name[index;kind]s=Ok(values,final)->Frame(heap s)(heap final).
Proof.
 intros Small Lookup AllocLookup CopyLookup Run.
 destruct(AguaLErecCiPool.meaning p fuel name allocName copyName index kind s values final
  Small Lookup AllocLookup CopyLookup Run)
 as(lo & amount & base & pointer & copy & Lo & Amount & Base & Values & Copied & Heap & Rest).
 rewrite Heap,Copied.
 eapply frame_trans;[apply allocation|].
 eapply frame_trans;[apply copied|].
 eapply frame_trans;[apply allocation|apply constant].
Qed.
Theorem constructor_reads c before after:Frame before after->StoreReadFrame(constructorSchema c)before after.
Proof.
 intro Effect;constructor.
 - exact(control_size _ _ Effect).
 - apply(controls _ _ Effect);vm_compute;discriminate.
 - apply(controls _ _ Effect);vm_compute;discriminate.
 - intros t Tier;unfold count;apply(controls _ _ Effect).
   destruct(tier_small_cases t Tier)as[Zero|One];subst t;destruct c;vm_compute;discriminate.
 - intro t;split;apply(arrays _ _ Effect);intro Same;apply(f_equal arr)in Same;
   cbn[arr tierA tier0]in Same;destruct c;discriminate.
Qed.
Theorem name_stores graph before after:Frame before after->NameStores graph before->NameStores graph after.
Proof.
 intros Effect Before;apply(name_stores_read_frame graph before after).
 - apply constructor_reads;exact Effect.
 - apply constructor_reads;exact Effect.
 - apply constructor_reads;exact Effect.
 - apply(arrays _ _ Effect);discriminate.
 - apply(arrays _ _ Effect);discriminate.
 - exact Before.
Qed.
Theorem name_level names levels before after:
 Frame before after->NameLevelState names levels before->NameLevelState names levels after.
Proof.
 intros Effect Before;apply(name_level_state_read_frame names levels before after).
 - intro c;apply constructor_reads;exact Effect.
 - apply(arrays _ _ Effect);discriminate.
 - apply(arrays _ _ Effect);discriminate.
 - intro t;apply(arrays _ _ Effect);intro Same;apply(f_equal arr)in Same;discriminate.
 - intro t;apply(arrays _ _ Effect);intro Same;apply(f_equal arr)in Same;discriminate.
 - intro t;apply(arrays _ _ Effect);intro Same;apply(f_equal arr)in Same;discriminate.
 - exact Before.
Qed.
Lemma pool before after:Frame before after->forall address,poolRead after address=poolRead before address.
Proof.
 intros Effect address;unfold poolRead;rewrite !read_word_nat;
 rewrite(arrays _ _ Effect);[reflexivity| |];
 intro Same;apply(f_equal arr)in Same;discriminate.
Qed.
Lemma pool_words count before after base index:Frame before after->
 poolWordsFrom count after base index=poolWordsFrom count before base index.
Proof.
 intro Effect;revert index;induction count as[|count IH];intro index;[reflexivity|].
 cbn[poolWordsFrom];rewrite(pool before after Effect),IH;reflexivity.
Qed.
Lemma universe_record before after tier index:Frame before after->
 universeListRecord after tier index=universeListRecord before tier index.
Proof.
 intro Effect;unfold universeListRecord,poolWords.
 rewrite !(read_framed_field _ _ _ _ _ _ (constructor_reads CLevels before after Effect)).
 apply pool_words;exact Effect.
Qed.
Lemma universe_tier rows before after tier:Frame before after->U tier<2->
 UniverseListTierObserved rows before tier->UniverseListTierObserved rows after tier.
Proof.
 intros Effect Tier[Count Records];constructor.
 - rewrite(read_frame_count _ _ _ (constructor_reads CLevels before after Effect)tier Tier);exact Count.
 - intros index key At;rewrite(universe_record before after tier index Effect);apply Records;exact At.
Qed.
Theorem universe_graph graph before after:
 Frame before after->UniverseListsObserved graph before->UniverseListsObserved graph after.
Proof.
 intros Effect[Open[Low High]];split.
 - rewrite(controls _ _ Effect);[exact Open|vm_compute;discriminate].
 - split;apply(universe_tier _ before after);try exact Effect;try exact Low;try exact High;reflexivity.
Qed.
Theorem expression_graph graph before after:Frame before after->ExprObserved graph before->ExprObserved graph after.
Proof.
 intros Effect Before;apply(expr_observed_read_frame graph before after).
 - intro c;apply constructor_reads;exact Effect.
 - apply pool;exact Effect.
 - exact Before.
Qed.
Theorem name_decoder graph before after fuel handle:Frame before after->NameStores graph before->
 denoteMemorySyntaxName after fuel handle=denoteMemorySyntaxName before fuel handle.
Proof.
 intros Effect Before.
 rewrite(name_memory_syntax_readback graph after fuel handle(name_stores graph before after Effect Before)).
 symmetry;apply name_memory_syntax_readback;exact Before.
Qed.
End AguaLErecGraphFrame.
Print Assumptions AguaLErecGraphFrame.invocation.
Print Assumptions AguaLErecGraphFrame.expression_graph.
