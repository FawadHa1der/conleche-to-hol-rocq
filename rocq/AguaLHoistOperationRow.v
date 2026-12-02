(** The literal tag-two test and name read agree with the operation selected
    by the source declaration, including the separate inductive-row case. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax SourceUsedConstants X64Words AguaL AguaLArenaMemory
 AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations AguaLFrontNameMeaning AguaLFrontDeclRichAssembly
 AguaLFrontDeclPushGeometry AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime
 AguaLFrontInductiveRowMeaning AguaLFrontInductiveLiveRow AguaLFrontFullDeclarationRow.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations
 AguaLFrontNameMeaning AguaLFrontDeclRichAssembly AguaLFrontDeclPushGeometry AguaLFrontDeclRowMeaning
 AguaLFrontDeclRowLifetime AguaLFrontInductiveRowMeaning AguaLFrontInductiveLiveRow AguaLFrontFullDeclarationRow.
Unset Implicit Arguments.
Module AguaLHoistOperationRow.
Definition OperationRow m row declaration:=match declaration with
 |DeclDefn cv _ _=>readWord m(tier0 67)(declField row 0)=W 2 /\
   FrontNameMeaning m(readWord m(tier0 67)(declField row 1))(cv_name cv)
 |_=>readWord m(tier0 67)(declField row 0)<>W 2 /\SourceUsedConstants.operation declaration=None end.
Local Opaque W readWord.
Theorem ordinary levels m row declaration:
 LiveDeclarationRow levels m row declaration->OperationRow m row declaration.
Proof.
 intros[(cv & value & [Name [Params TypeMeaning]] & Form & Body) Slice].
 cbn[declarationRow seq map nth]in Name,Form.
 inversion Form;subst;cbn[OperationRow SourceUsedConstants.operation];split;try reflexivity;try exact Name;try congruence.
 all:intro Same;match goal with H : W ?tag = ?cell |- _ => rewrite <- H in Same end;vm_compute in Same;discriminate.
Qed.
Lemma decoded_inductive_shape declaration infos params:
 decodeDeclaration declaration=Some(DeclInd infos params)->
 exists block number,declaration=DeclInd block number.
Proof.
 destruct declaration as[cv|cv value hint|cv value|cv value|kind|block number|kind cv];
 cbn[decodeDeclaration optionBind option_map];
 try(destruct(decodeConstant cv);cbn[optionBind option_map];try discriminate);
 try(destruct(decodeExpr value);cbn[option_map];try discriminate);
 try discriminate.
 intros;exists block,number;reflexivity.
Qed.
Theorem full levels m row declaration:
 FullDeclarationRow levels m row declaration->OperationRow m row declaration.
Proof.
 intros[Ordinary|[infos[params[lower[Decode[[base[count[parameterWord[Row Rest]]]]Owned]]]]]].
 - exact(ordinary levels m row declaration Ordinary).
 - destruct(decoded_inductive_shape declaration infos params Decode)as[block[number Equal]];subst declaration.
   split;[|reflexivity].
   pose proof(f_equal(fun values=>nth 0 values(W 0))Row)as Tag.
   cbn[declarationRow seq map nth]in Tag.
   change(readWord m(tier0 67)(declField row 0)=W 6)in Tag.
   change(readWord m(tier0 67)(declField row 0)<>W 2).
   rewrite Tag;intro Same;vm_compute in Same;discriminate.
Qed.
End AguaLHoistOperationRow.
Print Assumptions AguaLHoistOperationRow.full.
