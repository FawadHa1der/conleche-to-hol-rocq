(** Installed records and their parameter slices lie beyond the older block
    pointer table. Exact exterior preservation keeps their full meanings. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontParamPutRoom AguaLFrontParamPutValues AguaLFrontParamSlice
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentExtension AguaLFrontInductiveCvMeaning AguaLFrontInductiveCvMeaningFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontParamPutRoom AguaLFrontParamPutValues AguaLFrontParamSlice
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentExtension AguaLFrontInductiveCvMeaning AguaLFrontInductiveCvMeaningFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallAbove.
Definition PermanentCvAbove m q lower:=forall base,
 readWord m(tier0 68)(add q(W 1))=add base(W 1)->lower<=U base+1.
Local Opaque U W add.
Lemma install_sub_add_right x y:sub(add x y)y=x.
Proof.
 apply U_injective;rewrite sub_unsigned,add_unsigned,Zminus_mod_idemp_l.
 replace(U x+U y-U y)with(U x)by lia.
 rewrite Z.mod_small by apply U_range;reflexivity.
Qed.
Lemma install_add_right_injective x y z:add x z=add y z->x=y.
Proof. intro Equal;apply(f_equal(fun value=>sub value z))in Equal;rewrite !install_sub_add_right in Equal;exact Equal. Qed.
Theorem permanent_cv_above_pointer m q lower base:
 readWord m(tier0 68)(add q(W 1))=add base(W 1)->lower<=U base+1->PermanentCvAbove m q lower.
Proof.
 intros Pointer Lower candidate Read;rewrite Pointer in Read;apply install_add_right_injective in Read;subst candidate;exact Lower.
Qed.
Theorem permanent_extension_above_cell m final base size q width offset:
 PermanentExtension m final base size->PermanentOwned m q width->U base+U size<=U q->U offset<U width->
 readWord final(tier0 68)(add q offset)=readWord m(tier0 68)(add q offset).
Proof.
 intros Extension[Ready Owned]After Offset.
 destruct(work_block_address m 68 q width offset Ready Owned Offset)as[Address[[Positive Inside]Bound]].
 apply(permanent_extended_prefix _ _ _ _ Extension);[split;assumption|right;rewrite Address;pose proof(U_range offset);lia].
Qed.
Theorem permanent_cv_above_retained m final base size q lower:
 PermanentExtension m final base size->PermanentOwned m q(W 4)->U base+U size<=U q->
 PermanentCvAbove m q lower->PermanentCvAbove final q lower.
Proof.
 intros Extension Owned After Above candidate Read.
 rewrite(permanent_extension_above_cell _ _ _ _ _ _ (W 1)Extension Owned After ltac:(change(1<4);lia))in Read.
 exact(Above candidate Read).
Qed.
Theorem permanent_cv_extended_above names levels lists graph persistent scratch m final handles nameHandles levelHandles raw base size q decoded:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentExtension m final base size->PermanentOwned m q(W 4)->U base+U size<=U q->
 PermanentCvAbove m q(U base+U size)->PermanentCvMeaning levels m q decoded->
 PermanentCvMeaning levels final q decoded.
Proof.
 intros Before After Extension Owned Beyond Above Meaning.
 eapply permanent_cv_meaning_frame;[exact Before|exact After|exact Meaning| | |exact(permanent_extended_growth _ _ _ _ Extension)].
 - intros index Bound;apply(permanent_extension_above_cell _ _ _ _ _ _ _ Extension Owned Beyond).
   rewrite(permanent_offset_unsigned(W 4)index);change(U(W 4))with 4;lia.
 - intros pool count Slice Pointer;unfold paramWords;apply map_ext_in;intros index Member;apply in_seq in Member.
   assert(Index:0<=Z.of_nat index<U count).
   { pose proof(U_range count);rewrite <-(Z2Nat.id(U count))by lia;lia. }
   pose proof(param_slice_room m pool count(proj1 Owned)Slice)as Room.
   apply(permanent_extended_prefix _ _ _ _ Extension).
   + rewrite(proj2(param_entry_unsigned m pool count index(proj1(proj1 Owned))Room ltac:(lia))).
     unfold ParamSlice in Slice;pose proof(U_range pool);lia.
   + right;rewrite(proj2(param_entry_unsigned m pool count index(proj1(proj1 Owned))Room ltac:(lia))).
     pose proof(Above pool Pointer);lia.
Qed.
End AguaLFrontInductiveInstallAbove.
Print Assumptions AguaLFrontInductiveInstallAbove.permanent_cv_extended_above.
