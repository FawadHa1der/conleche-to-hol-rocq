(** Exact declaration order under chunk partition and array concatenation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportRoundsCounters ExportRoundsCounterOrder
 ExportRoundsLineOK ExportRoundsAllOK ExportRoundsGood ExportRoundsChunkOffsets ExportRoundsIncreasing.
Import ListNotations ScanTypes ExportRoundsCounters ExportRoundsCounterOrder.
Unset Implicit Arguments.
Module ExportRoundsDeclarationPieces.
Lemma accumulator T records:forall ct acc,ExportRoundsAllOK.declsAlong T ct records acc=
 acc++ExportRoundsAllOK.declsAlong T ct records[].
Proof.
 induction records as[|r rs IH];intros ct acc;[rewrite app_nil_r;reflexivity|].
 cbn[ExportRoundsAllOK.declsAlong];destruct(ExportRoundsLineOK.lineDecl T ct r).
 - rewrite(IH _ (acc++[d])),(IH _ [d]);rewrite app_assoc;reflexivity.
 - apply IH.
Qed.
Lemma append T left:forall ct right acc,ExportRoundsAllOK.declsAlong T ct(left++right)acc=
 ExportRoundsAllOK.declsAlong T(stepAll ct left)right(ExportRoundsAllOK.declsAlong T ct left acc).
Proof.
 induction left as[|r rs IH];intros ct right acc;[reflexivity|].
 cbn[ExportRoundsAllOK.declsAlong stepAll app];apply IH.
Qed.
Fixpoint pieces T ct chunks:=match chunks with
 |[]=>[]|rs::rest=>ExportRoundsAllOK.declsAlong T ct rs[]::pieces T(stepAll ct rs)rest end.
Theorem joined T chunks:forall ct acc,ExportRoundsAllOK.declsAlong T ct(concat chunks)acc=acc++concat(pieces T ct chunks).
Proof.
 induction chunks as[|rs rest IH];intros ct acc;[rewrite app_nil_r;reflexivity|].
 cbn[concat pieces];rewrite append,IH,(accumulator T rs ct acc),app_assoc;reflexivity.
Qed.
Theorem size T chunks:forall ct,length(pieces T ct chunks)=length chunks.
Proof. induction chunks;intro ct;cbn[pieces length];auto. Qed.
Theorem at_piece T chunks:forall ct c rs,nth_error chunks c=Some rs->
 nth_error(pieces T ct chunks)c=Some(ExportRoundsAllOK.declsAlong T(stepAll ct(concat(firstn c chunks)))rs[]).
Proof.
 induction chunks as[|head rest IH];intros ct[|c]rs Found;cbn[nth_error]in Found;try discriminate.
 - inversion Found;subst;reflexivity.
 - cbn[pieces nth_error firstn concat];rewrite stepAll_append;apply IH;exact Found.
Qed.
Theorem counter width P c0 bs c:
 ExportRoundsGood.ctr(ExportRoundsChunkOffsets.winCtx width P c0 bs)(ExportRoundsChunkOffsets.chunkOff width bs c)=
 stepAll c0(concat(firstn c(map(ExportRoundsChunkOffsets.recsOf width)bs))).
Proof.
 unfold ExportRoundsGood.ctr,ctrAt;cbn[ExportRoundsChunkOffsets.winCtx ExportRoundsGood.start ExportRoundsGood.records].
 rewrite ExportRoundsChunkOffsets.offset_length;unfold ExportRoundsChunkOffsets.chunkRecs.
 rewrite<-firstn_map,ExportRoundsIncreasing.prefix_concat;reflexivity.
Qed.
End ExportRoundsDeclarationPieces.
Print Assumptions ExportRoundsDeclarationPieces.joined.
