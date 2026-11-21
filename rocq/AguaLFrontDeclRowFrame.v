(** Actual declaration-row writes preserve all physical subobjects,
    including parameter-vector slices and nested expression literals. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLFrontParamPutValues
 AguaLFrontTenSourceState AguaLFrontDeclRowMeaning AguaLFrontDeclMeaningFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLFrontParamPutValues
 AguaLFrontTenSourceState AguaLFrontDeclRowMeaning AguaLFrontDeclMeaningFrame.
Unset Implicit Arguments.
Module AguaLFrontDeclRowFrame.
Theorem declaration_words_frame names levels lists graph persistent scratch m final handles nameHandles levelHandles raw values declaration:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 words final(tier0 68)=words m(tier0 68)->
 DeclarationWordsMeaning levels m values declaration->DeclarationWordsMeaning levels final values declaration.
Proof.
 intros Before After Array[cv[value[[Name[Params TypeRead]][Form Body]]]].
 assert(NameFrame:forall h n,FrontNameMeaning m h n->FrontNameMeaning final h n).
 { exact(declaration_name_frame names levels lists graph persistent scratch m final handles nameHandles levelHandles raw Before After). }
 assert(ExprFrame:forall h e,FullExpressionReadback levels m h e->FullExpressionReadback levels final h e).
 { exact(declaration_expression_frame names levels lists graph persistent scratch m final handles nameHandles levelHandles raw Before After). }
 exists cv,value;split.
 - split;[apply NameFrame;exact Name|split].
   + assert(Same:paramWords final(nth 2 values(W 0))(nth 3 values(W 0))=paramWords m(nth 2 values(W 0))(nth 3 values(W 0))).
     { unfold paramWords,readWord;rewrite Array;reflexivity. }
     rewrite Same;clear -Params NameFrame;induction Params;constructor;auto.
   + apply ExprFrame;exact TypeRead.
 - split;[exact Form|intro Has;apply ExprFrame,Body;exact Has].
Qed.
End AguaLFrontDeclRowFrame.
Print Assumptions AguaLFrontDeclRowFrame.declaration_words_frame.
