(** Checked recursor tail writes preserve the preceding tag/CV and both
    allocated parameter and rule vectors, yielding the complete source record. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontParamPutRoom AguaLFrontParamSlice AguaLFrontParamPutValues AguaLFrontTenSourceState AguaLFrontDeclSourceState
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentExtension
 AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentWords AguaLFrontInductiveCvMeaning AguaLFrontInductiveCvMeaningFrame
 AguaLFrontInductiveTypeTail AguaLFrontInductivePermanentRuleVector AguaLFrontInductivePermanentRuleExtension
 AguaLFrontInductiveRecPermanentInputs AguaLFrontInductiveRecInstallStores AguaLFrontInductiveRecMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontParamPutRoom AguaLFrontParamSlice AguaLFrontParamPutValues AguaLFrontTenSourceState AguaLFrontDeclSourceState
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentExtension
 AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentWords AguaLFrontInductiveCvMeaning AguaLFrontInductiveCvMeaningFrame
 AguaLFrontInductiveTypeTail AguaLFrontInductivePermanentRuleVector AguaLFrontInductivePermanentRuleExtension
 AguaLFrontInductiveRecPermanentInputs AguaLFrontInductiveRecInstallStores AguaLFrontInductiveRecMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecTail.
Local Opaque U W add.
Theorem permanent_rec_tail names levels lists graph persistent scratch m final handles nameHandles levelHandles raw q t cv major minor pool params lo count rules:
 PermanentOwned m q(W 9)->TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 readWord m(tier0 68)q=W 5->PermanentCvMeaning levels m(add q(W 1))cv->
 readWord m(tier0 68)(add(add q(W 1))(W 1))=add pool(W 1)->ParamSlice m pool params->U q+9<=U pool+1->
 U(recMajorWord m t)=Z.of_nat major->U(recMinorWord m t)=Z.of_nat minor->
 U count=Z.of_nat(List.length rules)->PermanentRuleVector levels m lo rules->
 (forall index,(index<List.length rules)%nat->U q+9<=U(permanentRuleAddress lo index))->
 final=permanentWords m q 5(indRecTailWords m t lo count)->
 PermanentOwned final q(W 9)/\TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw/\
 PermanentRecMeaning levels final q cv major minor rules.
Proof.
 intros Owned State Tag Cv Pointer Slice PoolAfter Major Minor Count Rules RuleAfter Memory.
 assert(Preserved:PermanentPreserved m final q(W 9)).
 { rewrite Memory;apply permanent_words_preserved;[exact Owned|change(5+4<=9);lia]. }
 assert(FinalState:TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw).
 { eapply decl_source_state;try exact State;try reflexivity;apply permanent_declaration_frame;exact(permanent_preserved_frame _ _ _ _ Preserved). }
 assert(Growth:U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0)))by(rewrite(permanent_preserved_header _ _ _ _ Preserved);lia).
 assert(Earlier:forall index,(index<5)%nat->readWord final(tier0 68)(permanentAddress q index)=readWord m(tier0 68)(permanentAddress q index)).
 { intros index Bound;rewrite Memory;apply permanent_words_outside with(size:=W 9);[exact Owned|change(5+4<=9);lia|change(Z.of_nat index<9);lia|left;exact Bound]. }
 assert(FinalCv:PermanentCvMeaning levels final(add q(W 1))cv).
 { eapply permanent_cv_meaning_frame;[exact State|exact FinalState|exact Cv| | |exact Growth].
   - intros index Bound;replace(add(add q(W 1))(W(Z.of_nat index)))with(permanentAddress q(Datatypes.S index)).
     + apply Earlier;lia.
     + do 4(destruct index as[|index];[rewrite add_assoc;reflexivity|]);lia.
   - intros base n BaseSlice BasePointer.
     assert(Equal:base=pool).
     { apply U_injective;pose proof(f_equal U BasePointer)as Eq;rewrite Pointer in Eq.
       rewrite(permanent_parameter_pointer m base n(proj1 Owned)BaseSlice),(permanent_parameter_pointer m pool params(proj1 Owned)Slice)in Eq;lia. }
     subst base;apply(permanent_parameter_words m final q(W 9)pool n Preserved(proj1 Owned)BaseSlice);change(U(W 9))with 9;exact PoolAfter. }
 assert(FinalRules:PermanentRuleVector levels final lo rules).
 { eapply permanent_rule_vector_extended;[exact State|exact FinalState|exact Rules|apply permanent_preserved_extended;exact Preserved|].
   intros index Bound;right;change(U(W 9))with 9;apply RuleAfter;exact Bound. }
 assert(Fields:forall index value,nth_error(indRecTailWords m t lo count)index=Some value->readWord final(tier0 68)(permanentAddress q(5+index))=value).
 { intros index value Found;rewrite Memory;eapply permanent_words_value;[exact Owned|change(5+4<=9);lia|exact Found]. }
 split;[exact(permanent_preserved_owned _ _ _ _ Preserved)|split;[exact FinalState|]].
 split;[pose proof(Earlier 0%nat ltac:(lia))as Same;change(readWord final(tier0 68)q=readWord m(tier0 68)q)in Same;rewrite Same;exact Tag|split;[exact FinalCv|split]].
 - pose proof(Fields 0%nat _ eq_refl)as Read;change(readWord final(tier0 68)(add q(W 5))=recMajorWord m t)in Read;rewrite Read;exact Major.
 - split.
   + pose proof(Fields 1%nat _ eq_refl)as Read;change(readWord final(tier0 68)(add q(W 6))=recMinorWord m t)in Read;rewrite Read;exact Minor.
   + exists lo,count;split;[exact(Fields 2%nat _ eq_refl)|split;[exact(Fields 3%nat _ eq_refl)|split;assumption]].
Qed.
End AguaLFrontInductiveRecTail.
Print Assumptions AguaLFrontInductiveRecTail.permanent_rec_tail.
