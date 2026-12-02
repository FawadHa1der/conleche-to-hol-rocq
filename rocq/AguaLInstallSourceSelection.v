(** Source-only draft: connect the actual physical pin scan and row tag to
    the source valueStep computation, including its concrete guard result.
    Ordinary row meaning, canonical pre-scratch names and the two physical
    read frames are explicit. Installation callee correctness is separate. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax.
From ConLeche Require Import BlockInstall.
From ConLeche Require Import CoreNative.
From ConLeche Require Import SourceTrustStage.
From ConLeche Require Import SourceCheckerSplit.
From ConLeche Require Import SourceValueInstall.
From ConLeche Require Import CachedIndexedValues.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLArenaNameGraph.
From ConLeche Require Import AguaLArenaNameStores.
From ConLeche Require Import AguaLFrontNameMeaning.
From ConLeche Require Import AguaLFrontDeclRichAssembly.
From ConLeche Require Import AguaLFrontDeclRowMeaning.
From ConLeche Require Import AguaLRomNamesPins.
From ConLeche Require Import AguaLInstallRowName.
From ConLeche Require Import AguaCheckerReservedNameValues.
From ConLeche Require Import AguaCheckerPinInMeaning.
From ConLeche Require Import AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph
 AguaLArenaNameStores AguaLFrontNameMeaning AguaLFrontDeclRichAssembly
 AguaLFrontDeclRowMeaning AguaLRomNamesPins AguaLInstallRowName.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallSourceSelection.
Local Opaque AguaCheckerSourceProgram exec invoke U W X64Words.eqb
 SourceValueInstall.guards SourceValueInstall.group.
Definition declarationTag d:=match d with
 |DeclAxiom _=>W 1|DeclDefn _ _ _=>W 2|DeclThm _ _=>W 3
 |DeclOpaque _ _=>W 4|DeclQuot _ _=>W 5|DeclInd _ _=>W 6|DeclBasis _=>W 0 end.
Lemma form_tag cv value height row declaration:
 DeclarationForm cv value height row declaration->
 nth 0 row(W 0)=declarationTag declaration.
Proof. intro Form;destruct Form;reflexivity. Qed.
Theorem physical_tag levels before after index declaration:
 words after(tier0 67)=words before(tier0 67)->
 DeclarationRowMeaning levels before index declaration->
 readWord after(tier0 67)(installTagIndex index)=declarationTag declaration.
Proof.
 intros Array(cv & value & Constant & Form & Body).
 pose proof(form_tag cv value(nth 7(declarationRow before index)(W 0))
  [nth 0(declarationRow before index)(W 0);nth 6(declarationRow before index)(W 0)]declaration Form)as Tag.
 cbn[nth declarationRow seq map]in Tag.
 rewrite tag_index;unfold readWord;rewrite Array;exact Tag.
Qed.
Theorem physical_name graph levels before after index declaration name:
 NameStores graph before->words after(tier0 67)=words before(tier0 67)->
 DeclarationRowMeaning levels before index declaration->decl_names declaration=[name]->
 FrontNameMeaning before(installName after index)name.
Proof.
 intros Stores Array Row Declared.
 destruct(AguaLInstallRowName.ordinary graph levels before after index declaration Stores Array Row)
  as(cv & value & Names & Meaning & Form).
 rewrite Declared in Names;injection Names as Equal;rewrite Equal;exact Meaning.
Qed.
Lemma one_not_zero:X64Words.eqb(W 1)(W 0)=false.
Proof. vm_compute;reflexivity. Qed.
(** Ordinary single-name rows represent only axiom, definition, theorem,
    opaque and quotient declarations. The source basis constructor and
    mutual inductive blocks use other representations; these exclusions
    do not establish correctness of their installation branches. *)
Theorem ordinary_excludes_inductive levels before index block parameters:
 ~DeclarationRowMeaning levels before index(DeclInd block parameters).
Proof. intros(cv & value & Constant & Form & Body);inversion Form. Qed.
Theorem ordinary_excludes_basis levels before index basis:
 ~DeclarationRowMeaning levels before index(DeclBasis basis).
Proof. intros(cv & value & Constant & Form & Body);inversion Form. Qed.
(** The theorem branch is selected directly by tag 3. It performs the
    header guard at installation; its proposition and value checks remain
    in the deferred TheoremValue group, as in SourceValueInstall. *)
Theorem theorem_selection levels before after index cv value fe:
 words after(tier0 67)=words before(tier0 67)->
 DeclarationRowMeaning levels before index(DeclThm cv value)->
 readWord after(tier0 67)(installTagIndex index)=W 3/\
 SourceValueInstall.valueStep fe(DeclThm cv value)=
 Some(BlockInstallation.bind(CachedIndexedValues.header fe cv)(fun _=>
  BlockInstallation.ret(CIThm cv,SourceValueInstall.group SourceCheckerSplit.TheoremValue cv value))).
Proof.
 intros Rows Declaration;split.
 - exact(physical_tag levels before after index(DeclThm cv value)Rows Declaration).
 - reflexivity.
Qed.
Theorem definition_selection before graph levels index cv value hint fe fuel s values final:
 NameStores graph before->nameScratchOpen graph=false->
 words(heap s)(tier0 67)=words before(tier0 67)->
 DeclarationRowMeaning levels before index(DeclDefn cv value hint)->
 NamesPinned before(W 1)checkerReservedPrimaryNames->
 (forall position,readWord(heap s)(tier0 128)position=readWord before(tier0 128)position)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"pin_in"
  [installName(heap s)index;W 15;W 30]s=Ok(values,final)->
 final=s/\SourceValueInstall.valueStep fe(DeclDefn cv value hint)=
 if X64Words.eqb(hd(W 0)values)(W 0)then
  Some(BlockInstallation.bind(SourceValueInstall.guards fe cv value)(fun _=>
   BlockInstallation.ret(CIDefn cv value hint,SourceValueInstall.group SourceCheckerSplit.DefinitionValue cv value)))
 else None.
Proof.
 intros Stores Closed Rows Declaration Pins Reads Run.
 pose proof(physical_name graph levels before(heap s)index(DeclDefn cv value hint)(cv_name cv)
  Stores Rows Declaration eq_refl)as Name.
 destruct(checker_pin_in_nat before graph fuel s(installName(heap s)index)(cv_name cv)values final
  Stores Closed Name Pins Reads Run)as[Final Values].
 split;[exact Final|].
 rewrite Values;cbn[hd SourceValueInstall.valueStep].
 destruct(orb(Syntax.Name_mem(cv_name cv)CoreNative.CoreNative.natOpNames)
  (Syntax.Name_mem(cv_name cv)CoreNative.CoreNative.natDivModNames));
 [rewrite one_not_zero|rewrite X64Words.eqb_refl];reflexivity.
Qed.
Theorem opaque_selection before graph levels index cv value fe fuel s values final:
 NameStores graph before->nameScratchOpen graph=false->
 words(heap s)(tier0 67)=words before(tier0 67)->
 DeclarationRowMeaning levels before index(DeclOpaque cv value)->
 NamesPinned before(W 1)checkerReservedPrimaryNames->
 (forall position,readWord(heap s)(tier0 128)position=readWord before(tier0 128)position)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"pin_in"
  [installName(heap s)index;W 44;W 46]s=Ok(values,final)->
 final=s/\SourceValueInstall.valueStep fe(DeclOpaque cv value)=
 if X64Words.eqb(hd(W 0)values)(W 0)then
  Some(BlockInstallation.bind(SourceValueInstall.guards fe cv value)(fun _=>
   BlockInstallation.ret(CIAxiom cv,SourceValueInstall.group SourceCheckerSplit.OpaqueValue cv value)))
 else None.
Proof.
 intros Stores Closed Rows Declaration Pins Reads Run.
 pose proof(physical_name graph levels before(heap s)index(DeclOpaque cv value)(cv_name cv)
  Stores Rows Declaration eq_refl)as Name.
 destruct(checker_pin_in_reduce before graph fuel s(installName(heap s)index)(cv_name cv)values final
  Stores Closed Name Pins Reads Run)as[Final Values].
 split;[exact Final|].
 rewrite Values;cbn[hd SourceValueInstall.valueStep].
 destruct(Syntax.Name_mem(cv_name cv)SourceTrustStage.SourceTrustStage.reduceOpNames);
 [rewrite one_not_zero|rewrite X64Words.eqb_refl];reflexivity.
Qed.
End AguaLInstallSourceSelection.
Print Assumptions AguaLInstallSourceSelection.physical_tag.
Print Assumptions AguaLInstallSourceSelection.ordinary_excludes_inductive.
Print Assumptions AguaLInstallSourceSelection.ordinary_excludes_basis.
Print Assumptions AguaLInstallSourceSelection.theorem_selection.
Print Assumptions AguaLInstallSourceSelection.definition_selection.
Print Assumptions AguaLInstallSourceSelection.opaque_selection.
