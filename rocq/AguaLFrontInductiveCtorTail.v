(** Checked constructor tail writes preserve the preceding tag/CV and the
    allocated parameter vector, yielding the complete source record. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontParamPutRoom AguaLFrontParamSlice AguaLFrontParamPutValues AguaLFrontTenSourceState AguaLFrontDeclSourceState
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentExtension
 AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentWords AguaLFrontInductiveCvMeaning AguaLFrontInductiveCvMeaningFrame
 AguaLFrontInductiveTypeTail
 AguaLFrontInductiveCtorInstallStores AguaLFrontInductiveCtorMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontParamPutRoom AguaLFrontParamSlice AguaLFrontParamPutValues AguaLFrontTenSourceState AguaLFrontDeclSourceState
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentExtension
 AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentWords AguaLFrontInductiveCvMeaning AguaLFrontInductiveCvMeaningFrame
 AguaLFrontInductiveTypeTail
 AguaLFrontInductiveCtorInstallStores AguaLFrontInductiveCtorMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorTail.
Local Opaque U W add.
Theorem permanent_ctor_tail names levels lists graph persistent scratch m final handles nameHandles levelHandles raw q t cv params fields pool count:
 PermanentOwned m q(W 7)->TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 readWord m(tier0 68)q=W 4->PermanentCvMeaning levels m(add q(W 1))cv->
 readWord m(tier0 68)(add(add q(W 1))(W 1))=add pool(W 1)->ParamSlice m pool count->U q+7<=U pool+1->
 U(readWord m(tier0 70)(add t(W 5)))=Z.of_nat params->
 U(readWord m(tier0 70)(add t(W 4)))=Z.of_nat fields->
 final=permanentWords m q 5(indCtorTailWords m t)->
 PermanentOwned final q(W 7)/\TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw/\
 PermanentCtorMeaning levels final q cv params fields.
Proof.
 intros Owned State Tag Cv Pointer Slice PoolAfter Params Fields Memory.
 assert(Preserved:PermanentPreserved m final q(W 7)).
 { rewrite Memory;apply permanent_words_preserved;[exact Owned|change(5+2<=7);lia]. }
 assert(FinalState:TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw).
 { eapply decl_source_state;try exact State;try reflexivity;apply permanent_declaration_frame;exact(permanent_preserved_frame _ _ _ _ Preserved). }
 assert(Growth:U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0)))by(rewrite(permanent_preserved_header _ _ _ _ Preserved);lia).
 assert(Earlier:forall index,(index<5)%nat->readWord final(tier0 68)(permanentAddress q index)=readWord m(tier0 68)(permanentAddress q index)).
 { intros index Bound;rewrite Memory;apply permanent_words_outside with(size:=W 7);[exact Owned|change(5+2<=7);lia|change(Z.of_nat index<7);lia|left;exact Bound]. }
 assert(FinalCv:PermanentCvMeaning levels final(add q(W 1))cv).
 { eapply permanent_cv_meaning_frame;[exact State|exact FinalState|exact Cv| | |exact Growth].
   - intros index Bound;replace(add(add q(W 1))(W(Z.of_nat index)))with(permanentAddress q(Datatypes.S index)).
     + apply Earlier;lia.
     + do 4(destruct index as[|index];[rewrite add_assoc;reflexivity|]);lia.
   - intros base n BaseSlice BasePointer.
     assert(Equal:base=pool).
     { apply U_injective;pose proof(f_equal U BasePointer)as Eq;rewrite Pointer in Eq.
       rewrite(permanent_parameter_pointer m base n(proj1 Owned)BaseSlice),(permanent_parameter_pointer m pool count(proj1 Owned)Slice)in Eq;lia. }
     subst base;apply(permanent_parameter_words m final q(W 7)pool n Preserved(proj1 Owned)BaseSlice);change(U(W 7))with 7;exact PoolAfter. }
 assert(Writes:forall index value,nth_error(indCtorTailWords m t)index=Some value->readWord final(tier0 68)(permanentAddress q(5+index))=value).
 { intros index value Found;rewrite Memory;eapply permanent_words_value;[exact Owned|change(5+2<=7);lia|exact Found]. }
 split;[exact(permanent_preserved_owned _ _ _ _ Preserved)|split;[exact FinalState|]].
 split;[pose proof(Earlier 0%nat ltac:(lia))as Same;change(readWord final(tier0 68)q=readWord m(tier0 68)q)in Same;rewrite Same;exact Tag|split;[exact FinalCv|split]].
 - pose proof(Writes 0%nat _ eq_refl)as Read;change(readWord final(tier0 68)(add q(W 5))=readWord m(tier0 70)(add t(W 5)))in Read;rewrite Read;exact Params.
 - pose proof(Writes 1%nat _ eq_refl)as Read;change(readWord final(tier0 68)(add q(W 6))=readWord m(tier0 70)(add t(W 4)))in Read;rewrite Read;exact Fields.
Qed.
End AguaLFrontInductiveCtorTail.
Print Assumptions AguaLFrontInductiveCtorTail.permanent_ctor_tail.
