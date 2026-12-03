(** Source-only graph preservation derived from the actual selective write.
    Name/level stores and physical expression observations retain the same
    logical graphs; later interning calls require genuine graph extensions. *)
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
From ConLeche Require Import AguaLIwReset.
Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
 AguaLArenaReadFrameStores AguaLArenaNameStores AguaLArenaNameLevelState AguaLArenaNameMemorySyntax
 AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
 AguaLArenaExprObservation AguaLArenaExprReadFrame AguaLIwReset.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLIwResetGraph.
Local Opaque U W add.
Lemma arrays m a:a<>tier0 1->words(iwResetMemory m)a=words m a.
Proof. intro Other;unfold iwResetMemory;apply words_set64_other;exact Other. Qed.
Lemma controls m i:W 200<>i->readWord(iwResetMemory m)(tier0 1)i=readWord m(tier0 1)i.
Proof. intro Other;unfold iwResetMemory;apply read_word_set64_index;exact Other. Qed.
Theorem constructor_reads c m:StoreReadFrame(constructorSchema c)m(iwResetMemory m).
Proof.
 constructor.
 - unfold iwResetMemory;apply size_set64.
 - apply controls;vm_compute;discriminate.
 - apply controls;vm_compute;discriminate.
 - intros t Tier;unfold count;apply controls.
   destruct(tier_small_cases t Tier)as[Zero|One];subst t;destruct c;vm_compute;discriminate.
 - intro t;split;apply arrays;intro Same;apply(f_equal arr)in Same;
   cbn[arr tierA tier0]in Same;destruct c;discriminate.
Qed.
Theorem name_stores graph m:NameStores graph m->NameStores graph(iwResetMemory m).
Proof.
 intro Before;apply(name_stores_read_frame graph m(iwResetMemory m));
 try apply constructor_reads;try(apply arrays;discriminate);exact Before.
Qed.
Theorem name_level names levels m:
 NameLevelState names levels m->NameLevelState names levels(iwResetMemory m).
Proof.
 intro Before;apply(name_level_state_read_frame names levels m(iwResetMemory m)).
 - intro c;apply constructor_reads.
 - apply arrays;discriminate.
 - apply arrays;discriminate.
 - intro t;apply arrays;intro Same;apply(f_equal arr)in Same;discriminate.
 - intro t;apply arrays;intro Same;apply(f_equal arr)in Same;discriminate.
 - intro t;apply arrays;intro Same;apply(f_equal arr)in Same;discriminate.
 - exact Before.
Qed.
Lemma pool m address:poolRead(iwResetMemory m)address=poolRead m address.
Proof.
 unfold poolRead,readWord;rewrite arrays;[reflexivity|].
 intro Same;apply(f_equal arr)in Same;discriminate.
Qed.
Lemma pool_words count m base index:
 poolWordsFrom count(iwResetMemory m)base index=poolWordsFrom count m base index.
Proof.
 revert index;induction count as[|count IH];intro index;[reflexivity|].
 cbn[poolWordsFrom];rewrite pool,IH;reflexivity.
Qed.
Lemma universe_record m tier index:
 universeListRecord(iwResetMemory m)tier index=universeListRecord m tier index.
Proof.
 unfold universeListRecord,poolWords.
 rewrite !(read_framed_field _ _ _ _ _ _ (constructor_reads CLevels m)).
 apply pool_words.
Qed.
Lemma universe_tier rows m tier:U tier<2->
 UniverseListTierObserved rows m tier->UniverseListTierObserved rows(iwResetMemory m)tier.
Proof.
 intros Tier [Count Records];constructor.
 - rewrite(read_frame_count _ _ _ (constructor_reads CLevels m)tier Tier);exact Count.
 - intros index key At;rewrite universe_record;apply Records;exact At.
Qed.
Theorem universe_graph graph m:
 UniverseListsObserved graph m->UniverseListsObserved graph(iwResetMemory m).
Proof.
 intros[Open[Low High]];split.
 - rewrite controls;[exact Open|vm_compute;discriminate].
 - split;apply universe_tier;try exact Low;try exact High;reflexivity.
Qed.
Theorem expression_graph graph m:ExprObserved graph m->ExprObserved graph(iwResetMemory m).
Proof.
 intro Before;apply(expr_observed_read_frame graph m(iwResetMemory m));
 [intro c;apply constructor_reads|apply pool|exact Before].
Qed.
Theorem name_decoder graph m fuel handle:NameStores graph m->
 denoteMemorySyntaxName(iwResetMemory m)fuel handle=denoteMemorySyntaxName m fuel handle.
Proof.
 intro Before;rewrite(name_memory_syntax_readback graph(iwResetMemory m)fuel handle(name_stores graph m Before)).
 symmetry;apply name_memory_syntax_readback;exact Before.
Qed.
End AguaLIwResetGraph.
Print Assumptions AguaLIwResetGraph.constructor_reads.
Print Assumptions AguaLIwResetGraph.name_decoder.
