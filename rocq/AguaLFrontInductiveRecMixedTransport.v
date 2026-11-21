(** Nested rule allocation may change both scratch arenas; all non-rule
    source fields are retained by their exact physical cells and input bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontSourceConstantPayload AguaLFrontInductiveRecStored.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontSourceConstantPayload AguaLFrontInductiveRecStored.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecMixedTransport.
Local Opaque U W add.
Theorem rec_field_mixed_transport m final base index record:
 (index<11)%nat->index<>9%nat->WordStoreFrame[70;71]%nat m final->
 readWord final(tier0 70)(add base(W(Z.of_nat(recFieldOffset index))))=readWord m(tier0 70)(add base(W(Z.of_nat(recFieldOffset index))))->
 RecFieldStored m base index record->RecFieldStored final base index record.
Proof.
 intros Bound Different Frame Cell Stored.
 assert(NotRules:forall values,recFieldValue record index<>RecRules values).
 { intro values;do 11(destruct index as[|index];[try discriminate;try congruence|]);lia. }
 unfold RecFieldStored in *;destruct(recFieldValue record index)eqn:Value;try exact I.
 - destruct Stored as[Read Range];split;[rewrite Cell;exact Read|exact Range].
 - rewrite Cell;exact Stored.
 - destruct Stored as[pointer[Read[ending Parsed]]];exists pointer;split;[rewrite Cell;exact Read|].
   exists ending;unfold frontInput;rewrite(word_store_bytes _ _ _ Frame);exact Parsed.
 - exfalso;exact(NotRules values eq_refl).
Qed.
End AguaLFrontInductiveRecMixedTransport.
Print Assumptions AguaLFrontInductiveRecMixedTransport.rec_field_mixed_transport.
