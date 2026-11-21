(** Typed hydrated records provide exactly the original CV getter inputs.
    Permanent storage writes preserve these scratch fields and source bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame ScanTypes
 AguaLFrontInputList AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload
 AguaLFrontInductiveTypeStored AguaLFrontInductiveRecStored AguaLFrontInductiveCtorStored.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame ScanTypes
 AguaLFrontInputList AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload
 AguaLFrontInductiveTypeStored AguaLFrontInductiveRecStored AguaLFrontInductiveCtorStored.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCvInputs.
Definition ScratchCvInputs m t cv:=
 NaturalValue(readWord m(tier0 70)t)(cvName cv)/\
 ListPointer m(readWord m(tier0 70)(add t(W 1)))(cvLevelParams cv)/\
 NaturalValue(readWord m(tier0 70)(add t(W 2)))(cvType cv).
Local Opaque U W add.
Lemma natural_word_value value:Z.of_nat value<wordModulus->NaturalValue(W(Z.of_nat value))value.
Proof. intros Fit Different;rewrite U_W,Z.mod_small by lia;apply Nat2Z.id. Qed.
Theorem type_cv_inputs m t record:TypeStored m t record->ScratchCvInputs m t(typeCV record).
Proof.
 intro Stored;destruct(Stored 6%nat ltac:(lia))as[Name N];destruct(Stored 10%nat ltac:(lia))as[Ty T].
 destruct(Stored 5%nat ltac:(lia))as[ps[Read Pointer]].
 cbn[TypeFieldStored typeFieldValue typeFieldOffset]in Name,N,Ty,T,Read;rewrite add_zero in Name.
 change(readWord m(tier0 70)(add t(W 2))=W(Z.of_nat(cvType(typeCV record))))in Ty.
 change(readWord m(tier0 70)(add t(W 1))=ps)in Read.
 unfold ScratchCvInputs;rewrite Name,Ty,Read;split;[apply natural_word_value;exact N|split;[exact Pointer|apply natural_word_value;exact T]].
Qed.
Theorem rec_cv_inputs m t record:RecStored m t record->ScratchCvInputs m t(recCV record).
Proof.
 intro Stored;destruct(Stored 4%nat ltac:(lia))as[Name N];destruct(Stored 10%nat ltac:(lia))as[Ty T].
 destruct(Stored 3%nat ltac:(lia))as[ps[Read Pointer]].
 cbn[RecFieldStored recFieldValue recFieldOffset]in Name,N,Ty,T,Read;rewrite add_zero in Name.
 change(readWord m(tier0 70)(add t(W 2))=W(Z.of_nat(cvType(recCV record))))in Ty.
 change(readWord m(tier0 70)(add t(W 1))=ps)in Read.
 unfold ScratchCvInputs;rewrite Name,Ty,Read;split;[apply natural_word_value;exact N|split;[exact Pointer|apply natural_word_value;exact T]].
Qed.
Theorem scratch_cv_inputs_frame m final t cv:
 WordStoreFrame[68]%nat m final->ScratchCvInputs m t cv->ScratchCvInputs final t cv.
Proof.
 intros Frame[Name[Pointer Ty]].
 assert(Array:words final(tier0 70)=words m(tier0 70)).
 { apply(word_store_arrays _ _ _ Frame);cbn;intuition discriminate. }
 unfold ScratchCvInputs,readWord in *;rewrite Array;split;[exact Name|split;[|exact Ty]].
 destruct Pointer as[ending Parsed];exists ending;unfold frontInput;rewrite(word_store_bytes _ _ _ Frame);exact Parsed.
Qed.
End AguaLFrontInductiveCvInputs.
Print Assumptions AguaLFrontInductiveCvInputs.type_cv_inputs.
Print Assumptions AguaLFrontInductiveCvInputs.rec_cv_inputs.
