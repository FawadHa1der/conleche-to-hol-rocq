(** Actual scanned owner chunks, flattened records and their exact offsets. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ExportStreamScan ExportRoundsGood ExportRoundsEmbedding.
Import ListNotations ScanTypes ExportRoundsGood ExportRoundsEmbedding.
Unset Implicit Arguments.
Module ExportRoundsChunkOffsets.
Definition recsOf width b:=ExportStreamScan.records(ExportStreamScan.scanChunk width b).
Definition chunkRecs width bs:=concat(map(recsOf width)bs).
Definition chunkOff width bs c:=fold_right Nat.add 0(map(fun b=>length(recsOf width b))(firstn c bs)).
Definition winCtx width P c0 bs:=mkWCtx P c0(chunkRecs width bs).
Lemma sum_length A(chunks:list(list A)):fold_right Nat.add 0(map (@length A) chunks)=length(concat chunks).
Proof. induction chunks;cbn[fold_right map concat length];[reflexivity|rewrite length_app,IHchunks;reflexivity]. Qed.
Theorem offset_length width bs c:chunkOff width bs c=length(chunkRecs width(firstn c bs)).
Proof. unfold chunkOff,chunkRecs;rewrite<-sum_length,map_map;reflexivity. Qed.
Theorem offset_end width bs:chunkOff width bs(length bs)=length(chunkRecs width bs).
Proof. rewrite offset_length,firstn_all;reflexivity. Qed.
Theorem embedded width P c0 bs:forall c b,nth_error bs c=Some b->
 Emb(winCtx width P c0 bs)P c0(chunkOff width bs c)(recsOf width b).
Proof.
 induction bs as[|head bs IH];intros[|c]b Found;cbn[nth_error]in Found;try discriminate.
 - inversion Found;subst b;split;[reflexivity|split;[reflexivity|split]].
   + cbn[chunkOff firstn map fold_right winCtx records chunkRecs concat];rewrite length_app;lia.
   + intros q r At;cbn[chunkOff firstn map fold_right winCtx records chunkRecs concat Nat.add].
     rewrite nth_error_app1;[exact At|apply nth_error_Some;rewrite At;discriminate].
 - destruct(IH c b Found)as[_[_[Bound At]]];split;[reflexivity|split;[reflexivity|split]].
   + change(chunkOff width bs c+length(recsOf width b)<=length(chunkRecs width bs))in Bound.
     change(length(recsOf width head)+chunkOff width bs c+length(recsOf width b)<=length(recsOf width head++chunkRecs width bs)).
     rewrite length_app;lia.
   + intros q r Q;cbn[chunkOff firstn map fold_right winCtx records chunkRecs concat].
     rewrite nth_error_app2 by lia;change(nth_error(chunkRecs width bs)(length(recsOf width head)+chunkOff width bs c+q-length(recsOf width head))=Some r).
     replace(length(recsOf width head)+chunkOff width bs c+q-length(recsOf width head))with(chunkOff width bs c+q)by lia.
     exact(At q r Q).
Qed.
Theorem successor width bs c b:nth_error bs c=Some b->
 chunkOff width bs(S c)=chunkOff width bs c+length(recsOf width b).
Proof.
 revert bs b;induction c;intros[|head bs]b Found;cbn[nth_error]in Found;try discriminate.
 - inversion Found;subst;cbn[chunkOff firstn map fold_right];lia.
 - cbn[chunkOff firstn map fold_right];change(length(recsOf width head)+chunkOff width bs(S c)=length(recsOf width head)+chunkOff width bs c+length(recsOf width b)).
   rewrite(IHc bs b Found);lia.
Qed.
End ExportRoundsChunkOffsets.
Print Assumptions ExportRoundsChunkOffsets.embedded.
