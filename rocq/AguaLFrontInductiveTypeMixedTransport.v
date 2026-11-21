(** Constructor-ID allocation may change both scratch arenas; all other
    source fields are retained by their exact physical cells and input bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontSourceConstantPayload AguaLFrontInductiveTypeStored.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontSourceConstantPayload AguaLFrontInductiveTypeStored.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeMixedTransport.
Local Opaque U W add.
Theorem type_field_mixed_transport m final base index record:
 (index<11)%nat->index<>1%nat->WordStoreFrame[70;71]%nat m final->
 readWord final(tier0 70)(add base(W(Z.of_nat(typeFieldOffset index))))=readWord m(tier0 70)(add base(W(Z.of_nat(typeFieldOffset index))))->
 TypeFieldStored m base index record->TypeFieldStored final base index record.
Proof.
 intros Bound Different Frame Cell Stored.
 assert(NotIds:forall values,typeFieldValue record index<>TypeIds values).
 { intro values;do 11(destruct index as[|index];[try discriminate;try congruence|]);lia. }
 unfold TypeFieldStored in *;destruct(typeFieldValue record index)eqn:Value;try exact I.
 - destruct Stored as[Read Range];split;[rewrite Cell;exact Read|exact Range].
 - rewrite Cell;exact Stored.
 - destruct Stored as[pointer[Read[ending Parsed]]];exists pointer;split;[rewrite Cell;exact Read|].
   exists ending;unfold frontInput;rewrite(word_store_bytes _ _ _ Frame);exact Parsed.
 - exfalso;exact(NotIds values eq_refl).
Qed.
End AguaLFrontInductiveTypeMixedTransport.
Print Assumptions AguaLFrontInductiveTypeMixedTransport.type_field_mixed_transport.
