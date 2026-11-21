(** Actual expression ID publication preserves the complete shared literal
    raw-key store and its computed expression-row projection. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLArenaPoolReadback AguaLArenaUniverseListRelation
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralGraphStore AguaLFrontExprIdFrame AguaLFrontExprIdListFrame.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLArenaPoolReadback AguaLArenaUniverseListRelation
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralGraphStore AguaLFrontExprIdFrame AguaLFrontExprIdListFrame.
Unset Implicit Arguments.
Module AguaLFrontExprIdLiteralFrame.
Theorem expr_id_literal_store m final on persistent scratch:FrontExprIdFrame m final->
 LiteralRawStore m on persistent scratch->LiteralRawStore final on persistent scratch.
Proof.
 intros Frame Store;pose proof(front_expr_id_store_frame CLit m final Frame)as Read.
 assert(Pool:forall o l,poolWords final o l=poolWords m o l).
 { intros o l;apply pool_words_arrays_frame;apply expr_id_nonfront_array;try exact Frame;discriminate. }
 eapply read_framed_store;[exact Read| | | |exact Store].
 - intros t i key;unfold LiteralRawRecord;rewrite !(read_framed_field _ m final t i _ Read),Pool;auto.
 - intros t i;unfold literalRawStoredHash;apply read_framed_field;exact Read.
 - intros t i key;unfold literalRawStoredHash;rewrite(read_framed_field _ m final t i _ Read);auto.
Qed.
Theorem expr_id_literal_graph graph m final persistent scratch:FrontExprIdFrame m final->
 LiteralGraphStore graph m persistent scratch->LiteralGraphStore graph final persistent scratch.
Proof.
 intros Frame[Store VP VS PP PS];constructor;try assumption;eapply expr_id_literal_store;eassumption.
Qed.
End AguaLFrontExprIdLiteralFrame.
Print Assumptions AguaLFrontExprIdLiteralFrame.expr_id_literal_graph.
