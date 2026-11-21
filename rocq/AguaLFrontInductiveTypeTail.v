(** The type record's capability writes preserve its preceding CV, tag and
    later parameter slice. The separation comes from the twenty-word record
    allocation and the actual parameter allocation origin. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontParamPutRoom AguaLFrontParamSlice AguaLFrontParamPutValues
 AguaLFrontTenSourceState AguaLFrontDeclSourceState AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentGeometry
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveCvMeaningFrame AguaLFrontInductiveCapsLayout.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontParamPutRoom AguaLFrontParamSlice AguaLFrontParamPutValues
 AguaLFrontTenSourceState AguaLFrontDeclSourceState AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentGeometry
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveCvMeaningFrame AguaLFrontInductiveCapsLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeTail.
Definition PermanentTypeMeaning levels m q cv:=readWord m(tier0 68)q=W 3/\
 PermanentCvMeaning levels m(add q(W 1))cv/\CapsStored m(add q(W 5)).
Local Opaque U W add.
Lemma permanent_parameter_pointer m base count:
 ParamReady m->ParamSlice m base count->U(add base(W 1))=U base+1.
Proof.
 intros[Small Ready]Slice;unfold ParamSmall in Small;unfold ParamSlice in Slice.
 rewrite add_unsigned;change(U(W 1))with 1;apply Z.mod_small;pose proof(U_range base);pose proof(U_range count);lia.
Qed.
Theorem permanent_type_tail names levels lists graph persistent scratch m final handles nameHandles levelHandles raw q cv pool count:
 PermanentOwned m q(W 20)->
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 readWord m(tier0 68)q=W 3->PermanentCvMeaning levels m(add q(W 1))cv->
 readWord m(tier0 68)(add(add q(W 1))(W 1))=add pool(W 1)->
 ParamSlice m pool count->U q+20<=U pool+1->
 PermanentPreserved m final(add q(W 5))(W 15)->CapsStored final(add q(W 5))->
 PermanentOwned final q(W 20)/\
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw/\
 PermanentTypeMeaning levels final q cv.
Proof.
 intros Owned State Tag Cv Pointer Slice PoolAfter Preserved Caps.
 pose proof Owned as[Ready Block].
 assert(FinalState:TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw).
 { eapply decl_source_state;try exact State;try reflexivity;apply permanent_declaration_frame;exact(permanent_preserved_frame _ _ _ _ Preserved). }
 assert(Five:U(add q(W 5))=U q+5).
 { exact(proj1(work_block_address m 68 q(W 20)(W 5)Ready Block ltac:(change(5<20);lia))). }
 assert(One:U(add q(W 1))=U q+1).
 { exact(proj1(work_block_address m 68 q(W 20)(W 1)Ready Block ltac:(change(1<20);lia))). }
 assert(Growth:U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0))).
 { rewrite(permanent_preserved_header _ _ _ _ Preserved);lia. }
 split;[eapply permanent_owned_growth;[exact Owned|exact(proj1(permanent_preserved_owned _ _ _ _ Preserved))|exact Growth]|split;[exact FinalState|]].
 split;[rewrite(permanent_preserved_outside _ _ _ _ Preserved q);[exact Tag|left;rewrite Five;lia]|split;[|exact Caps]].
 eapply permanent_cv_meaning_frame;[exact State|exact FinalState|exact Cv| | |exact Growth].
 - intros index Bound;apply(permanent_preserved_outside _ _ _ _ Preserved);left;rewrite Five.
   assert(Index:U(W(Z.of_nat index))=Z.of_nat index)by(rewrite U_W;apply Z.mod_small;unfold wordModulus;lia).
   rewrite add_unsigned,One,Index,Z.mod_small;[lia|].
   destruct Ready as[Small Limit];unfold ParamSmall in Small;destruct Block as[Positive Span];change(U(W 20))with 20 in Span;lia.
 - intros base n BaseSlice BasePointer.
   assert(Equal:base=pool).
   { apply U_injective;pose proof(f_equal U BasePointer)as Eq;rewrite Pointer in Eq.
     rewrite(permanent_parameter_pointer m base n Ready BaseSlice),(permanent_parameter_pointer m pool count Ready Slice)in Eq;lia. }
   subst base;apply(permanent_parameter_words m final(add q(W 5))(W 15)pool n Preserved Ready BaseSlice).
   rewrite Five;change(U(W 15))with 15;lia.
Qed.
End AguaLFrontInductiveTypeTail.
Print Assumptions AguaLFrontInductiveTypeTail.permanent_type_tail.
