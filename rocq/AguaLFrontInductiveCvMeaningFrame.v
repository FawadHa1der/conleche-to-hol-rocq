(** A permanent CV survives later record construction when its four physical
    words and allocated parameter vector are retained. Source stores provide
    the full physical name/type interpretation on both sides. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory
 AguaLFrontTenSourceState AguaLFrontDeclMeaningFrame AguaLFrontNameMeaning AguaLFrontParamPutValues AguaLFrontParamSlice
 AguaLFrontInductiveCvMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory
 AguaLFrontTenSourceState AguaLFrontDeclMeaningFrame AguaLFrontNameMeaning AguaLFrontParamPutValues AguaLFrontParamSlice
 AguaLFrontInductiveCvMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCvMeaningFrame.
Local Opaque U W add.
Theorem permanent_cv_meaning_frame names levels lists graph persistent scratch m final handles nameHandles levelHandles raw q decoded:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentCvMeaning levels m q decoded->
 (forall index,(index<4)%nat->readWord final(tier0 68)(add q(W(Z.of_nat index)))=readWord m(tier0 68)(add q(W(Z.of_nat index))))->
 (forall base count,ParamSlice m base count->readWord m(tier0 68)(add q(W 1))=add base(W 1)->paramWords final base count=paramWords m base count)->
 U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0))->
 PermanentCvMeaning levels final q decoded.
Proof.
 intros Before After[nh[th[base[count[cv[Fields[Slice[Name[Params[Ty Decode]]]]]]]]]]Cells Words Growth.
 exists nh,th,base,count,cv;split.
 - destruct Fields as[NameRead[PointerRead[CountRead TypeRead]]];unfold PermanentCvFields.
   pose proof(Cells 0%nat ltac:(lia))as Zero;rewrite add_zero in Zero.
   assert(One:readWord final(tier0 68)(add q(W 1))=readWord m(tier0 68)(add q(W 1)))by exact(Cells 1%nat ltac:(lia)).
   assert(Two:readWord final(tier0 68)(add q(W 2))=readWord m(tier0 68)(add q(W 2)))by exact(Cells 2%nat ltac:(lia)).
   assert(Three:readWord final(tier0 68)(add q(W 3))=readWord m(tier0 68)(add q(W 3)))by exact(Cells 3%nat ltac:(lia)).
   rewrite Zero,One,Two,Three;repeat split;assumption.
 - split;[eapply param_slice_monotone;[exact Slice|exact Growth]|split].
   + exact(declaration_name_frame names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw Before After nh _ Name).
   + split.
     * rewrite Words;[|exact Slice|exact(proj1(proj2 Fields))].
       induction Params;constructor;[exact(declaration_name_frame names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw Before After _ _ H)|exact IHParams].
     * split;[exact(declaration_expression_frame names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw Before After th _ Ty)|exact Decode].
Qed.
End AguaLFrontInductiveCvMeaningFrame.
Print Assumptions AguaLFrontInductiveCvMeaningFrame.permanent_cv_meaning_frame.
