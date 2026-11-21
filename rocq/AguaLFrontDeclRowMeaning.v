(** Concrete declaration-row interpretation. Types and values are read
    from the physical expression graph; parameter names are read from the
    allocated vector, not supplied as an abstract lookup function. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaFullExprMemory
 AguaLFrontNameMeaning AguaLFrontParamPutValues AguaLFrontDeclPushGeometry
 AguaLFrontApplyDeclCode AguaLFrontDeclRichAssembly.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaFullExprMemory
 AguaLFrontNameMeaning AguaLFrontParamPutValues AguaLFrontDeclPushGeometry
 AguaLFrontApplyDeclCode AguaLFrontDeclRichAssembly.
Unset Implicit Arguments.
Module AguaLFrontDeclRowMeaning.
Definition FullExpressionReadback levels m handle value:=exists nf lf ef,
 denoteFullMemoryExpr levels m nf lf ef handle=Some value.
Definition ConstantWordsMeaning levels m values cv:=
 FrontNameMeaning m(nth 1 values(W 0))(cv_name cv)/\
 Forall2(FrontNameMeaning m)(paramWords m(nth 2 values(W 0))(nth 3 values(W 0)))(cv_lparams cv)/\
 FullExpressionReadback levels m(nth 4 values(W 0))(cv_type cv).
Definition DeclarationWordsMeaning levels m values declaration:=exists cv value,
 ConstantWordsMeaning levels m values cv/\
 DeclarationForm cv value(nth 7 values(W 0))[nth 0 values(W 0);nth 6 values(W 0)]declaration/\
 (declHasValue(nth 0 values(W 0))=true->FullExpressionReadback levels m(nth 5 values(W 0))value).
Definition declarationRow m index:=map(fun field=>readWord m(tier0 67)(declField index(Z.of_nat field)))(seq 0 8).
Definition DeclarationRowMeaning levels m index declaration:=DeclarationWordsMeaning levels m(declarationRow m index)declaration.
Theorem declaration_row_readback m index values:
 List.length values=8%nat->
 (forall field,(field<8)%nat->readWord m(tier0 67)(declField index(Z.of_nat field))=nth field values(W 0))->
 declarationRow m index=values.
Proof.
 intros Length Fields;unfold declarationRow;cbn[seq map];rewrite !Fields by lia.
 destruct values as[|a[|b[|c[|d[|e[|f[|g[|h rest]]]]]]]];cbn[List.length]in Length;try discriminate.
 destruct rest;[reflexivity|cbn[List.length]in Length;discriminate].
Qed.
Theorem declaration_row_meaning levels m index values declaration:
 List.length values=8%nat->
 (forall field,(field<8)%nat->readWord m(tier0 67)(declField index(Z.of_nat field))=nth field values(W 0))->
 DeclarationWordsMeaning levels m values declaration->DeclarationRowMeaning levels m index declaration.
Proof. intros Length Fields Meaning;unfold DeclarationRowMeaning;rewrite(declaration_row_readback m index values Length Fields);exact Meaning. Qed.
End AguaLFrontDeclRowMeaning.
Print Assumptions AguaLFrontDeclRowMeaning.declaration_row_meaning.
