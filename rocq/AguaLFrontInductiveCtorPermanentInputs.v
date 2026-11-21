(** Hydrated constructor metadata gives exact CV getter inputs and both
    nontruncated cardinalities, retained across all permanent-array writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame ScanTypes
 AguaLFrontInductiveCtorStored AguaLFrontInductiveCvInputs AguaLFrontInductiveRuleVectorFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame ScanTypes
 AguaLFrontInductiveCtorStored AguaLFrontInductiveCvInputs AguaLFrontInductiveRuleVectorFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorPermanentInputs.
Definition CtorPermanentInputs m base record:=ScratchCvInputs m base(ctorCV record)/\
 U(readWord m(tier0 70)(add base(W 5)))=Z.of_nat(ctorNumParams record)/\
 U(readWord m(tier0 70)(add base(W 4)))=Z.of_nat(ctorNumFields record).
Local Opaque U W add.
Theorem ctor_permanent_inputs m base record:CtorStored m base record->CtorPermanentInputs m base record.
Proof.
 intro Stored;destruct(Stored 4%nat ltac:(lia))as[Name NameBound];destruct(Stored 7%nat ltac:(lia))as[Ty TypeBound].
 destruct(Stored 3%nat ltac:(lia))as[pointer[Read Pointer]].
 cbn[CtorFieldStored ctorFieldValue ctorFieldOffset]in Name,NameBound,Ty,TypeBound,Read.
 rewrite add_zero in Name.
 change(readWord m(tier0 70)(add base(W 2))=W(Z.of_nat(cvType(ctorCV record))))in Ty.
 change(readWord m(tier0 70)(add base(W 1))=pointer)in Read.
 destruct(Stored 6%nat ltac:(lia))as[Params ParamsBound];destruct(Stored 5%nat ltac:(lia))as[Fields FieldsBound].
 change(readWord m(tier0 70)(add base(W 5))=W(Z.of_nat(ctorNumParams record)))in Params.
 change(readWord m(tier0 70)(add base(W 4))=W(Z.of_nat(ctorNumFields record)))in Fields.
 split.
 - unfold ScratchCvInputs;rewrite Name,Ty,Read;split;[apply natural_word_value;exact NameBound|split;[exact Pointer|apply natural_word_value;exact TypeBound]].
 - rewrite Params,Fields;split;rewrite U_W;apply Z.mod_small;lia.
Qed.
Theorem ctor_permanent_inputs_frame m final base record:
 WordStoreFrame[68]%nat m final->CtorPermanentInputs m base record->CtorPermanentInputs final base record.
Proof.
 intros Frame[Cv[Params Fields]];split;[exact(scratch_cv_inputs_frame _ _ _ _ Frame Cv)|].
 rewrite(work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate)),
 (work_read_frame _ _ _ 70 _ Frame ltac:(cbn;intuition discriminate));split;assumption.
Qed.
End AguaLFrontInductiveCtorPermanentInputs.
Print Assumptions AguaLFrontInductiveCtorPermanentInputs.ctor_permanent_inputs.
