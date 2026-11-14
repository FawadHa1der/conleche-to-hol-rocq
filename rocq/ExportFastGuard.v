(** Successful source chunk parsing derives the cumulative size bound from
    its own executed guard, independently of scanner representation facts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Frontend ExportLocated ExportFastDriver ExportFastChunks.
Unset Implicit Arguments.
Module ExportFastGuard.
Theorem chunks:forall input width st carry number total out,total<width->
 ExportFastDriver.chunks width st carry number total input=inr out->
 total+length(concatBytes input)<width.
Proof.
 induction input as[|buffer rest ih];intros width st carry number total out bounded accepted.
 - cbn[concatBytes length];lia.
 - cbn[ExportFastDriver.chunks]in accepted;unfold ExportFastDriver.chunkStep in accepted;rewrite ExportFastChunks.carried_buffer in accepted.
   destruct(width<=?total+length buffer)eqn:guard;[discriminate|];apply Nat.leb_gt in guard.
   destruct(ExportFastDriver.feedChunk width st(carry++buffer)0 number)as[reason|[[next lineNo]endpoint]]eqn:fed.
   + discriminate.
   + cbn in accepted.
   pose proof(ih width next(skipn endpoint(carry++buffer))lineNo(total+length buffer)out guard accepted)as result.
   cbn[concatBytes];rewrite length_app;lia.
Qed.
Theorem accepted:forall input out,ExportFastDriver.parseChunks input=inr out->length(concatBytes input)<ExportLocated.addressSpace.
Proof. intros;exact(chunks input ExportLocated.addressSpace StateD_init nil 0 0 out ExportLocated.address_positive H). Qed.
End ExportFastGuard.
Print Assumptions ExportFastGuard.accepted.
