(** The literal bucket append writes one head or link, then its tail.
    Pointer words encode positions plus one, with zero marking an end. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLHoistFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLHoistFrame.
Unset Implicit Arguments.
Module AguaLHoistBucketMemory.
Definition bucketCell base position:=sub(add base position)(W 1).
Definition appendMemory m heads tails next index mark:=
 let first:=readWord m(tier0 200)(bucketCell heads mark)in
 let linked:=if eqb first(W 0)
  then set64 m(tier0 200)(bucketCell heads mark)(add index(W 1))
  else set64 m(tier0 200)(bucketCell next(readWord m(tier0 200)(bucketCell tails mark)))(add index(W 1))in
 set64 linked(tier0 200)(bucketCell tails mark)(add index(W 1)).
Definition bucketMemory m target heads tails next index:=
 let mark:=readWord m(tier0 200)(add target index)in
 if eqb mark(W 0)then m else appendMemory m heads tails next index mark.
Local Opaque U W add sub readWord set64 eqb.
Theorem append_frame m heads tails next index mark:HoistFrame m(appendMemory m heads tails next index mark).
Proof.
 unfold appendMemory;destruct(eqb(readWord m(tier0 200)(bucketCell heads mark))(W 0));
 match goal with|-HoistFrame ?before(set64 ?middle _ _ _)=>
  eapply(AguaLHoistFrame.trans before middle _);[apply AguaLHoistFrame.array_write;lia|apply AguaLHoistFrame.array_write;lia]
 end.
Qed.
Theorem frame m target heads tails next index:HoistFrame m(bucketMemory m target heads tails next index).
Proof. unfold bucketMemory;destruct(eqb(readWord m(tier0 200)(add target index))(W 0));[apply AguaLHoistFrame.refl|apply append_frame]. Qed.
Theorem arrays m target heads tails next index array:array<>tier0 200->
 words(bucketMemory m target heads tails next index)array=words m array.
Proof.
 intro Other;unfold bucketMemory;destruct(eqb(readWord m(tier0 200)(add target index))(W 0));[reflexivity|].
 unfold appendMemory;destruct(eqb(readWord m(tier0 200)(bucketCell heads(readWord m(tier0 200)(add target index))))(W 0));
 repeat rewrite words_set64_other by exact Other;reflexivity.
Qed.
Theorem control m target heads tails next index address:
 readWord(bucketMemory m target heads tails next index)(tier0 1)address=readWord m(tier0 1)address.
Proof.
 unfold bucketMemory;destruct(eqb(readWord m(tier0 200)(add target index))(W 0));[reflexivity|].
 unfold appendMemory;destruct(eqb(readWord m(tier0 200)(bucketCell heads(readWord m(tier0 200)(add target index))))(W 0));
 repeat rewrite read_word_set64_other by discriminate;reflexivity.
Qed.
End AguaLHoistBucketMemory.
Print Assumptions AguaLHoistBucketMemory.frame.
