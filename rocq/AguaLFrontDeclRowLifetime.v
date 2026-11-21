(** Old declarations keep their full physical interpretation when later
    declarations append parameter vectors. Each retained slice is explicitly
    bounded by the old allocated header; the growth proof supplies its frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning
 AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontParamSlice
 AguaLFrontDeclRowMeaning AguaLFrontDeclMeaningFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning
 AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontParamSlice
 AguaLFrontDeclRowMeaning AguaLFrontDeclMeaningFrame.
Unset Implicit Arguments.
Module AguaLFrontDeclRowLifetime.
Definition LiveDeclarationWords levels m values declaration:=
 DeclarationWordsMeaning levels m values declaration/\ParamSlice m(nth 2 values(W 0))(nth 3 values(W 0)).
Definition LiveDeclarationRow levels m index declaration:=LiveDeclarationWords levels m(declarationRow m index)declaration.
Theorem declaration_words_parameter_growth names levels lists graph persistent scratch m final handles nameHandles levelHandles raw values declaration:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->ParamReady m->
 ParamPrefix m final(readWord m(tier0 68)(W 0))->
 (U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0)))%Z->
 LiveDeclarationWords levels m values declaration->LiveDeclarationWords levels final values declaration.
Proof.
 intros Before After Ready Prefix Monotone[[cv[value[[Name[Params TypeRead]][Form Body]]]]Slice].
 assert(NameFrame:forall h n,FrontNameMeaning m h n->FrontNameMeaning final h n).
 { exact(declaration_name_frame names levels lists graph persistent scratch m final handles nameHandles levelHandles raw Before After). }
 assert(ExprFrame:forall h e,FullExpressionReadback levels m h e->FullExpressionReadback levels final h e).
 { exact(declaration_expression_frame names levels lists graph persistent scratch m final handles nameHandles levelHandles raw Before After). }
 split;[exists cv,value;split|eapply param_slice_monotone;[exact Slice|exact Monotone]].
 - split;[apply NameFrame;exact Name|split].
   + rewrite(param_slice_words_frame m final _ _ Ready Slice Prefix);clear -Params NameFrame;induction Params;constructor;auto.
   + apply ExprFrame;exact TypeRead.
 - split;[exact Form|intro Has;apply ExprFrame,Body;exact Has].
Qed.
Theorem declaration_rows_parameter_growth names levels lists graph persistent scratch m final handles nameHandles levelHandles raw index declaration:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->ParamReady m->
 ParamPrefix m final(readWord m(tier0 68)(W 0))->
 (U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0)))%Z->
 words final(tier0 67)=words m(tier0 67)->
 LiveDeclarationRow levels m index declaration->LiveDeclarationRow levels final index declaration.
Proof.
 intros Before After Ready Prefix Monotone Array Row.
 assert(Same:declarationRow final index=declarationRow m index).
 { unfold declarationRow,readWord;rewrite Array;reflexivity. }
 unfold LiveDeclarationRow in *;rewrite Same.
 exact(declaration_words_parameter_growth names levels lists graph persistent scratch m final handles nameHandles levelHandles raw
 (declarationRow m index)declaration Before After Ready Prefix Monotone Row).
Qed.
End AguaLFrontDeclRowLifetime.
Print Assumptions AguaLFrontDeclRowLifetime.declaration_rows_parameter_growth.
