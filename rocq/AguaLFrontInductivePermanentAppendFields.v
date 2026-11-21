(** All cells of an earlier owned record survive a permanent append. The
    same prefix retains each previously allocated parameter slice. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom
 AguaLFrontParamSlice AguaLFrontParamPutValues AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentAppend
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveCvMeaningFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom
 AguaLFrontParamSlice AguaLFrontParamPutValues AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentAppend
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveCvMeaningFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductivePermanentAppendFields.
Local Opaque U W add.
Theorem permanent_appended_cell m final q size offset:
 PermanentAppended m final->PermanentOwned m q size->U offset<U size->
 readWord final(tier0 68)(add q offset)=readWord m(tier0 68)(add q offset).
Proof.
 intros Appended[Ready Block]Offset;apply(permanent_appended_prefix _ _ Appended).
 destruct(work_block_address m 68 q size offset Ready Block Offset)as[Address[[Positive Within]Bound]].
 split;assumption.
Qed.
Theorem permanent_appended_word m final q size index:
 PermanentAppended m final->PermanentOwned m q size->Z.of_nat index<U size->
 readWord final(tier0 68)(permanentAddress q index)=readWord m(tier0 68)(permanentAddress q index).
Proof.
 intros Appended Owned Index;rewrite permanent_address_add;apply(permanent_appended_cell _ _ _ _ _ Appended Owned).
 rewrite(permanent_offset_unsigned size index Index);exact Index.
Qed.
Theorem permanent_cv_appended names levels lists graph persistent scratch m final handles nameHandles levelHandles raw q decoded:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentAppended m final->PermanentOwned m q(W 4)->PermanentCvMeaning levels m q decoded->
 PermanentCvMeaning levels final q decoded.
Proof.
 intros Before After Appended Owned Meaning.
 eapply permanent_cv_meaning_frame;[exact Before|exact After|exact Meaning| | |exact(permanent_appended_growth _ _ Appended)].
 - intros index Bound;apply(permanent_appended_cell _ _ q(W 4)_ Appended Owned).
   rewrite U_W,Z.mod_small;[change(Z.of_nat index<4);lia|unfold wordModulus;lia].
 - intros base count Slice Pointer;exact(param_slice_words_frame m final base count(proj1 Owned)Slice(permanent_appended_prefix _ _ Appended)).
Qed.
End AguaLFrontInductivePermanentAppendFields.
Print Assumptions AguaLFrontInductivePermanentAppendFields.permanent_cv_appended.
