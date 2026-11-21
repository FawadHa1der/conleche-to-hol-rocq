(** Literal raw records and collision slots survive the actual footprints of
    every earlier expression constructor, including constant list hydration. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaStoreReadFrame
 AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLArenaUniverseListRelation AguaLArenaPoolReadback
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralGraphStore AguaLArenaLiteralPoolBounded
 AguaLFrontSevenAuxiliaryFrame AguaLFrontConstantPrefixFrame AguaLFrontConstantCallFrame AguaLFrontConstantLiteralFrame AguaLFrontLiteralStoreFrame.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaStoreReadFrame
 AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLArenaUniverseListRelation AguaLArenaPoolReadback
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralGraphStore AguaLArenaLiteralPoolBounded
 AguaLFrontSevenAuxiliaryFrame AguaLFrontConstantPrefixFrame AguaLFrontConstantCallFrame AguaLFrontConstantLiteralFrame AguaLFrontLiteralStoreFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLiteralReadFrame.
Theorem literal_read_frame_store m final on persistent scratch:
 StoreReadFrame(constructorSchema CLit)m final->(forall o l,poolWords final o l=poolWords m o l)->
 LiteralRawStore m on persistent scratch->LiteralRawStore final on persistent scratch.
Proof.
 intros Read Pool Store;eapply read_framed_store;[exact Read| | | |exact Store].
 - intros t i key;unfold LiteralRawRecord;rewrite !(read_framed_field _ m final t i _ Read),Pool;auto.
 - intros t i;unfold literalRawStoredHash;apply read_framed_field;exact Read.
 - intros t i key;unfold literalRawStoredHash;rewrite(read_framed_field _ m final t i _ Read);auto.
Qed.
Theorem auxiliary_literal_store m final on persistent scratch:SevenAuxiliaryFrame m final->
 LiteralRawStore m on persistent scratch->LiteralRawStore final on persistent scratch.
Proof.
 intro Frame;apply literal_read_frame_store.
 - apply(auxiliary_store _ _ Frame);left;reflexivity.
 - intros o l;apply pool_words_arrays_frame;apply(auxiliary_arrays _ _ Frame);left;reflexivity.
Qed.
Theorem extra_literal_store c col m final on persistent scratch:c<>CLit->col<>2%nat->col<>3%nat->col<>0%nat->
 ExtraConstructorFrame c col m final->LiteralRawStore m on persistent scratch->LiteralRawStore final on persistent scratch.
Proof.
 intros Different Rec Slot Pool Frame;apply literal_read_frame_store.
 - apply extra_store_read_frame with(c:=c)(col:=col);assumption.
 - intros o l;apply pool_words_arrays_frame;apply(extra_arrays _ _ _ _ Frame);
   try(cbn[arr tier0];congruence);try(destruct c;discriminate);discriminate.
Qed.
Theorem constant_call_literal_store m final on persistent scratch:ConstantCallFrame m final->LiteralPoolBounded m->
 LiteralRawStore m on persistent scratch->LiteralRawStore final on persistent scratch.
Proof.
 intros[built[[written[Pool[Prefix[Top Lists]]]]Const]]Bounds Store.
 apply(extra_literal_store CConst 60 built final on persistent scratch);try discriminate;try exact Const.
 apply(extra_literal_store CLevels 58 written built on persistent scratch);try discriminate;try exact Lists.
 exact(literal_store_pool_frame m written on persistent scratch Pool Prefix Bounds Store).
Qed.
Theorem auxiliary_literal_graph graph m final persistent scratch:SevenAuxiliaryFrame m final->
 LiteralGraphStore graph m persistent scratch->LiteralGraphStore graph final persistent scratch.
Proof. intros Frame[Store VP VS PP PS];constructor;try assumption;eapply auxiliary_literal_store;eassumption. Qed.
Theorem constant_call_literal_graph graph m final persistent scratch:ConstantCallFrame m final->LiteralPoolBounded m->
 LiteralGraphStore graph m persistent scratch->LiteralGraphStore graph final persistent scratch.
Proof. intros Frame Bounds[Store VP VS PP PS];constructor;try assumption;eapply constant_call_literal_store;eassumption. Qed.
End AguaLFrontLiteralReadFrame.
Print Assumptions AguaLFrontLiteralReadFrame.auxiliary_literal_graph.
Print Assumptions AguaLFrontLiteralReadFrame.constant_call_literal_graph.
