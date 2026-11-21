(** Enclosing-record writes transport unchanged typed type-object fields, including
    source parameter slices and physically stored nested constructor-ID vectors. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontSourceConstantPayload
 AguaLFrontInductiveIdVector AguaLFrontInductiveTypeStored.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontSourceConstantPayload
 AguaLFrontInductiveIdVector AguaLFrontInductiveTypeStored.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeTransport.
Local Opaque U W add.
Theorem type_field_transport m final base index record:
 WordStoreFrame[70]%nat m final->
 readWord final(tier0 70)(add base(W(Z.of_nat(typeFieldOffset index))))=readWord m(tier0 70)(add base(W(Z.of_nat(typeFieldOffset index))))->
 readWord final(tier0 70)(add base(W 4))=readWord m(tier0 70)(add base(W 4))->
 TypeFieldStored m base index record->TypeFieldStored final base index record.
Proof.
 intros Frame Cell Count Stored;unfold TypeFieldStored in *;destruct(typeFieldValue record index);try exact I.
 - destruct Stored as[Read Range];split;[rewrite Cell;exact Read|exact Range].
 - rewrite Cell;exact Stored.
 - destruct Stored as[pointer[Read[ending Parsed]]];exists pointer;split;[rewrite Cell;exact Read|].
   exists ending;unfold frontInput;rewrite(word_store_bytes _ _ _ Frame);exact Parsed.
 - destruct Stored as[pointer[Read[Amount Vector]]];exists pointer;split;[rewrite Cell;exact Read|split;[rewrite Count;exact Amount|]].
   eapply id_vector_frame;[exact Frame|cbn;intuition discriminate|exact Vector].
Qed.
End AguaLFrontInductiveTypeTransport.
Print Assumptions AguaLFrontInductiveTypeTransport.type_field_transport.
