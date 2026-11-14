(** Every original window record belongs to one concrete scanned owner chunk. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ExportRoundsChunkOffsets.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsWindowPositions.
Lemma locate A(chunks:list(list A)):forall p r,nth_error(concat chunks)p=Some r->
 exists c xs q,nth_error chunks c=Some xs/\nth_error xs q=Some r/\p=length(concat(firstn c chunks))+q.
Proof.
 induction chunks as[|xs chunks IH];intros p r Found;[destruct p;discriminate|].
 cbn[concat]in Found;destruct(Nat.lt_ge_cases p(length xs)).
 - rewrite nth_error_app1 in Found by exact H;exists 0,xs,p;repeat split;assumption||reflexivity.
 - rewrite nth_error_app2 in Found by exact H.
   destruct(IH(p-length xs)r Found)as[c[ys[q[Chunk[Value Position]]]]].
   exists(S c),ys,q;split;[exact Chunk|split;[exact Value|]].
   cbn[firstn concat];rewrite length_app;lia.
Qed.
Theorem record width bs p r:nth_error(ExportRoundsChunkOffsets.chunkRecs width bs)p=Some r->
 exists c b q,nth_error bs c=Some b/\nth_error(ExportRoundsChunkOffsets.recsOf width b)q=Some r/\
 p=ExportRoundsChunkOffsets.chunkOff width bs c+q.
Proof.
 intro Found;destruct(locate _ _ p r Found)as[c[xs[q[Chunk[Value Position]]]]].
 rewrite nth_error_map in Chunk;destruct(nth_error bs c)as[b|]eqn:Byte;[|discriminate];cbn[option_map]in Chunk;inversion Chunk;subst xs.
 exists c,b,q;split;[exact Byte|split;[exact Value|]].
 rewrite ExportRoundsChunkOffsets.offset_length;unfold ExportRoundsChunkOffsets.chunkRecs;rewrite<-firstn_map;exact Position.
Qed.
End ExportRoundsWindowPositions.
Print Assumptions ExportRoundsWindowPositions.record.
