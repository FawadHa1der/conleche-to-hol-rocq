(** Unchanged constructor cells retain complete metadata, including the
    optional value cells only when the source field is present. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontSourceConstantPayload
 AguaLFrontInductiveCtorStored.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontSourceConstantPayload
 AguaLFrontInductiveCtorStored.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorTransport.
Local Opaque U W add.
Theorem ctor_field_transport m final base index record:
 (index<8)%nat->WordStoreFrame[70]%nat m final->
 readWord final(tier0 70)(add base(W(Z.of_nat(ctorFieldOffset index))))=readWord m(tier0 70)(add base(W(Z.of_nat(ctorFieldOffset index))))->
 ((index<2)%nat->readWord final(tier0 70)(add base(add(W(Z.of_nat(ctorFieldOffset index)))(W 1)))=
 readWord m(tier0 70)(add base(add(W(Z.of_nat(ctorFieldOffset index)))(W 1))))->
 CtorFieldStored m base index record->CtorFieldStored final base index record.
Proof.
 intros Bound Frame Cell Next Stored.
 assert(Optional:forall value,ctorFieldValue record index=CtorOptional value->(index<2)%nat).
 { intros value Value;do 8(destruct index as[|index];[try lia;try discriminate|]);lia. }
 unfold CtorFieldStored in *;destruct(ctorFieldValue record index)eqn:Value.
 - destruct value as[value|].
   + destruct Stored as[Present[Read Range]];split;[rewrite Cell;exact Present|split;[rewrite Next;[exact Read|eapply Optional;reflexivity]|exact Range]].
   + rewrite Cell;exact Stored.
 - destruct Stored as[Read Range];split;[rewrite Cell;exact Read|exact Range].
 - rewrite Cell;exact Stored.
 - destruct Stored as[pointer[Read[ending Parsed]]];exists pointer;split;[rewrite Cell;exact Read|].
   exists ending;unfold frontInput;rewrite(word_store_bytes _ _ _ Frame);exact Parsed.
Qed.
End AguaLFrontInductiveCtorTransport.
Print Assumptions AguaLFrontInductiveCtorTransport.ctor_field_transport.
