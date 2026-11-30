(** Every cell in an already allocated record survives a permanent-prefix
    extension, including all parameter slices and complete CV readback. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontParamSlice AguaLFrontParamPutValues
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveCvMeaningFrame AguaLFrontInductiveReadbackFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontParamSlice AguaLFrontParamPutValues
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveCvMeaningFrame AguaLFrontInductiveReadbackFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductivePrefixRead.
Local Opaque U W add.
Theorem permanent_prefix_cell m final base size offset:
 PermanentOwned m base size->ParamPrefix m final(readWord m(tier0 68)(W 0))->U offset<U size->
 readWord final(tier0 68)(add base offset)=readWord m(tier0 68)(add base offset).
Proof.
 intros[Ready Block]Prefix Offset;apply Prefix.
 destruct(work_block_address m 68 base size offset Ready Block Offset)as[Address[Inside Bound]];exact Inside.
Qed.
Theorem permanent_prefix_natural m final base size index:
 PermanentOwned m base size->ParamPrefix m final(readWord m(tier0 68)(W 0))->Z.of_nat index<U size->
 readWord final(tier0 68)(permanentAddress base index)=readWord m(tier0 68)(permanentAddress base index).
Proof.
 intros Owned Prefix Offset;rewrite permanent_address_add;apply(permanent_prefix_cell _ _ _ _ _ Owned Prefix).
 now rewrite(permanent_offset_unsigned size index Offset).
Qed.
Theorem permanent_prefix_base m final base size:
 PermanentOwned m base size->ParamPrefix m final(readWord m(tier0 68)(W 0))->0<U size->
 readWord final(tier0 68)base=readWord m(tier0 68)base.
Proof. intros Owned Prefix Positive;pose proof(permanent_prefix_cell m final base size(W 0)Owned Prefix Positive)as Same;now rewrite add_zero in Same. Qed.
Theorem permanent_cv_prefix_readback levels nextLevels m final q decoded:
 InductiveReadbackFrame levels nextLevels m final->
 PermanentOwned m q(W 4)->ParamPrefix m final(readWord m(tier0 68)(W 0))->
 U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0))->
 PermanentCvMeaning levels m q decoded->PermanentCvMeaning nextLevels final q decoded.
Proof.
 intros Readback Owned Prefix Growth Meaning.
 eapply permanent_cv_readback_frame;[exact Readback|exact Meaning| | |exact Growth].
 - intros index Bound;apply(permanent_prefix_cell _ _ _ _ _ Owned Prefix).
   rewrite(permanent_offset_unsigned(W 4)index);change(U(W 4))with 4;lia.
 - intros base count Slice Pointer;exact(param_slice_words_frame m final base count(proj1 Owned)Slice Prefix).
Qed.
Theorem permanent_cv_prefix names levels lists graph persistent scratch m final handles nameHandles levelHandles raw q decoded:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentOwned m q(W 4)->ParamPrefix m final(readWord m(tier0 68)(W 0))->
 U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0))->
 PermanentCvMeaning levels m q decoded->PermanentCvMeaning levels final q decoded.
Proof.
 intros Before After Owned Prefix Growth Meaning.
 eapply permanent_cv_meaning_frame;[exact Before|exact After|exact Meaning| | |exact Growth].
 - intros index Bound;apply(permanent_prefix_cell _ _ _ _ _ Owned Prefix).
   rewrite(permanent_offset_unsigned(W 4)index);change(U(W 4))with 4;lia.
 - intros base count Slice Pointer;exact(param_slice_words_frame m final base count(proj1 Owned)Slice Prefix).
Qed.
End AguaLFrontInductivePrefixRead.
Print Assumptions AguaLFrontInductivePrefixRead.permanent_cv_prefix.
