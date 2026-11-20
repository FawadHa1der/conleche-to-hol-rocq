(** The full seven earlier constructor stores survive constant-list hydration,
    list interning and replacement of only constant rows. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
 AguaLArenaExprGraph AguaLArenaExprConstUpdate AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout
 AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLArenaSortStoreFrames AguaLMetadataTripleReadFrame
 AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame AguaLFrontConstantPrefixFrame.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
 AguaLArenaExprGraph AguaLArenaExprConstUpdate AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout
 AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLArenaSortStoreFrames AguaLMetadataTripleReadFrame
 AguaLFrontBasicExprStores AguaLFrontTripleExprStores AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame AguaLFrontConstantPrefixFrame.
Unset Implicit Arguments.
Module AguaLFrontConstantSevenStores.
Theorem string_store_read_frame c m final:StringWriteFrame m final->StoreReadFrame(constructorSchema c)m final.
Proof.
 intro Frame;constructor.
 - apply(string_frame_sizes _ _ Frame).
 - exact(string_generation _ _ Frame).
 - exact(string_open _ _ Frame).
 - intros t Tier;exact(string_constructor_count c _ _ t Tier Frame).
 - intro t;exact(string_constructor_arrays c _ _ t Frame).
Qed.
Theorem triple_stores_string graph m final:StringWriteFrame m final->TripleExprStores graph m->TripleExprStores graph final.
Proof.
 intros Frame[[Bvar Sort Packed]Triples];constructor;[constructor|].
 - unfold BvarExprStore in *;eapply read_framed_word_store;[apply string_store_read_frame;exact Frame|exact Bvar].
 - unfold SortStore in *;eapply read_framed_word_column;[apply string_store_read_frame;exact Frame| |exact Sort].
   intro t;apply(string_frame_arrays _ _ Frame);[discriminate|intro E;apply(f_equal arr)in E;discriminate].
 - intro k;unfold PackedExprStore in *;eapply read_framed_packed_store;[apply string_store_read_frame;exact Frame|exact(Packed k)].
 - intro k;unfold TripleExprStore in *;eapply read_framed_triple_store;[apply string_store_read_frame;exact Frame|exact(Triples k)].
Qed.
Theorem triple_stores_extra c col graph m final:
 (c=CLevels /\col=58%nat \/c=CConst /\col=60%nat)->
 ExtraConstructorFrame c col m final->TripleExprStores graph m->TripleExprStores graph final.
Proof.
 intros Which Frame[[Bvar Sort Packed]Triples];constructor;[constructor|].
 - unfold BvarExprStore in *;apply read_framed_word_store with(m:=m);[|exact Bvar].
   apply extra_store_read_frame with(c:=c)(col:=col);try exact Frame;destruct Which as[[-> ->]|[-> ->]];discriminate.
 - unfold SortStore in *;apply read_framed_word_column with(m:=m);[| |exact Sort].
   + apply extra_store_read_frame with(c:=c)(col:=col);try exact Frame;destruct Which as[[-> ->]|[-> ->]];discriminate.
   + intro t;apply(extra_arrays _ _ _ _ Frame);try(destruct Which as[[-> ->]|[-> ->]];discriminate).
 - intro k;unfold PackedExprStore in *;apply read_framed_packed_store with(m:=m);[|exact(Packed k)].
   apply extra_store_read_frame with(c:=c)(col:=col);try exact Frame;destruct Which as[[-> ->]|[-> ->]];destruct k;discriminate.
 - intro k;unfold TripleExprStore in *;apply read_framed_triple_store with(m:=m);[|exact(Triples k)].
   apply extra_store_read_frame with(c:=c)(col:=col);try exact Frame;destruct Which as[[-> ->]|[-> ->]];destruct k;discriminate.
Qed.
Theorem triple_stores_constant_prefix graph m final:ConstantPrefixFrame m final->TripleExprStores graph m->TripleExprStores graph final.
Proof.
 intros[written[Pool[Prefix[Top Intern]]]]Stores.
 apply triple_stores_extra with(c:=CLevels)(col:=58%nat)(m:=written);[left;auto|exact Intern|].
 exact(triple_stores_string graph _ _ Pool Stores).
Qed.
Theorem triple_stores_constant_update graph m final persistent scratch:
 ExtraConstructorFrame CConst 60 m final->TripleExprStores graph m->
 TripleExprStores(exprConstUpdate graph persistent scratch)final.
Proof.
 intros Frame Stores;pose proof(triple_stores_extra CConst 60 graph _ _ (or_intror(conj eq_refl eq_refl))Frame Stores)as[[Bvar Sort Packed]Triples].
 constructor;[constructor|].
 - exact Bvar.
 - exact Sort.
 - intro k;destruct k;exact(Packed _).
 - intro k;destruct k;exact(Triples _).
Qed.
End AguaLFrontConstantSevenStores.
Print Assumptions AguaLFrontConstantSevenStores.triple_stores_constant_prefix.
Print Assumptions AguaLFrontConstantSevenStores.triple_stores_constant_update.
