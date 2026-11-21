(** Actual pool-prefix writes preserve the entire shared literal table, including
    every physical raw key, collision slot and projected expression row. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaUniverseListPoolBounded
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralPoolBounded AguaLArenaLiteralGraphStore
 AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame AguaLFrontStringStoreFrame.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaUniverseListPoolBounded
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralPoolBounded AguaLArenaLiteralGraphStore
 AguaLFrontStringWriteFrame AguaLFrontStringArenaFrame AguaLFrontStringStoreFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLiteralStoreFrame.
Local Opaque U W.
Theorem literal_store_pool_frame m final on persistent scratch:
 StringWriteFrame m final->PoolPrefixAgree m final(poolTop m)->LiteralPoolBounded m->
 LiteralRawStore m on persistent scratch->LiteralRawStore final on persistent scratch.
Proof.
 intros Frame Prefix Bounds Store;eapply string_frame_store;[exact Frame| | | |exact Store].
 - intros t i key Tier Index Record;unfold LiteralRawRecord in *.
   rewrite !(string_constructor_field CLit m final t i _ Frame).
   rewrite(pool_words_prefix m final(poolTop m)_ _ Prefix(Bounds t i Tier Index));exact Record.
 - intros t i;unfold literalRawStoredHash;apply string_constructor_field;exact Frame.
 - intros t i key;unfold literalRawStoredHash;rewrite(string_constructor_field CLit m final t i _ Frame);auto.
Qed.
Theorem literal_graph_pool_frame graph m final persistent scratch:
 StringWriteFrame m final->PoolPrefixAgree m final(poolTop m)->LiteralPoolBounded m->
 LiteralGraphStore graph m persistent scratch->LiteralGraphStore graph final persistent scratch.
Proof.
 intros Frame Prefix Bounds[Store VP VS PP PS];constructor;try assumption.
 eapply literal_store_pool_frame;eassumption.
Qed.
End AguaLFrontLiteralStoreFrame.
Print Assumptions AguaLFrontLiteralStoreFrame.literal_graph_pool_frame.
