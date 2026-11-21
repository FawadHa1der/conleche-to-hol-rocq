(** Enclosing-record writes transport unchanged typed fields, including
    source parameter slices and physically stored nested rule vectors. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontSourceConstantPayload
 AguaLFrontInductiveRuleVectorFrame AguaLFrontInductiveRecStored.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontSourceConstantPayload
 AguaLFrontInductiveRuleVectorFrame AguaLFrontInductiveRecStored.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecTransport.
Local Opaque U W add.
Theorem rec_field_transport m final base index record:
 WordStoreFrame[70]%nat m final->
 readWord final(tier0 70)(add base(W(Z.of_nat(recFieldOffset index))))=readWord m(tier0 70)(add base(W(Z.of_nat(recFieldOffset index))))->
 readWord final(tier0 70)(add base(W 10))=readWord m(tier0 70)(add base(W 10))->
 RecFieldStored m base index record->RecFieldStored final base index record.
Proof.
 intros Frame Cell Count Stored;unfold RecFieldStored in *;destruct(recFieldValue record index);try exact I.
 - destruct Stored as[Read Range];split;[rewrite Cell;exact Read|exact Range].
 - rewrite Cell;exact Stored.
 - destruct Stored as[pointer[Read[ending Parsed]]];exists pointer;split;[rewrite Cell;exact Read|].
   exists ending;unfold frontInput;rewrite(word_store_bytes _ _ _ Frame);exact Parsed.
 - destruct Stored as[pointer[Read[Amount Vector]]];exists pointer;split;[rewrite Cell;exact Read|split;[rewrite Count;exact Amount|]].
   eapply rule_vector_frame;[exact Frame|cbn;intuition discriminate|exact Vector].
Qed.
End AguaLFrontInductiveRecTransport.
Print Assumptions AguaLFrontInductiveRecTransport.rec_field_transport.
