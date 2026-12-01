(** Physical row lookup agrees with the declared source names for both
    ordinary and complete inductive declarations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLFrontPersistentNameEquality AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry
 AguaLFrontDeclRichAssembly AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime AguaLFrontInductiveRowMeaning
 AguaLDeclDeclares AguaLDeclNameSequence AguaLDeclNamesVector.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLFrontPersistentNameEquality AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry
 AguaLFrontDeclRichAssembly AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime AguaLFrontInductiveRowMeaning
 AguaLDeclDeclares AguaLDeclNameSequence AguaLDeclNamesVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDeclRowNames.
Lemma decl_lookup_base index:add(W 1)(mul(W 8)index)=declRowBase index.
Proof. unfold declRowBase;f_equal;unfold mul;f_equal;apply Z.mul_comm. Qed.
Lemma declaration_form_names cv value height tag aux declaration:
 DeclarationForm cv value height[tag;aux]declaration->
 decl_names declaration=[cv_name cv]/\X64Words.eqb tag(W 6)=false.
Proof. intro Form;inversion Form;subst;split;reflexivity. Qed.
Theorem ordinary_row_declares graph levels m index declaration key name:
 NameStores graph m->nameScratchOpen graph=false->FrontNameMeaning m key name->
 LiveDeclarationRow levels m index declaration->
 declDeclares m index key=Syntax.Name_mem name(decl_names declaration).
Proof.
 intros Stores Closed Key[(cv & value & [Name [Params TypeMeaning]] & Form & Body)Slice].
 destruct(declaration_form_names cv value(nth 7(declarationRow m index)(W 0))
   (nth 0(declarationRow m index)(W 0))(nth 6(declarationRow m index)(W 0))declaration Form)as[Names Tag].
 cbn[declarationRow seq map nth]in Name,Tag;unfold declField in Name,Tag;rewrite add_zero in Tag.
 unfold declDeclares;rewrite decl_lookup_base,Tag.
 change(FrontNameMeaning m(readWord m(tier0 67)(add(declRowBase index)(W 1)))(cv_name cv))in Name.
 rewrite(comparison graph m _ key(cv_name cv)name Stores Closed Name Key),source_name_equal_sym,Names.
 cbn[Syntax.Name_mem];rewrite orb_false_r;reflexivity.
Qed.
Theorem inductive_row_declares graph levels m index lower infos params key name:
 NameStores graph m->nameScratchOpen graph=false->FrontNameMeaning m key name->
 PermanentIndRow levels m index lower infos params->
 declDeclares m index key=Syntax.Name_mem name(map ci_name infos).
Proof.
 intros Stores Closed Key(base & count & parameterWord & Row & Count & Params & Vector).
 assert(Tag:readWord m(tier0 67)(declField index 0)=W 6).
 { pose proof(f_equal(fun values=>nth 0 values(W 0))Row)as Cell;cbn[declarationRow seq map nth]in Cell;exact Cell. }
 assert(Pointers:readWord m(tier0 67)(declField index 2)=base).
 { pose proof(f_equal(fun values=>nth 2 values(W 0))Row)as Cell;cbn[declarationRow seq map nth]in Cell;exact Cell. }
 assert(Size:readWord m(tier0 67)(declField index 3)=count).
 { pose proof(f_equal(fun values=>nth 3 values(W 0))Row)as Cell;cbn[declarationRow seq map nth]in Cell;exact Cell. }
 unfold declField in Tag,Pointers,Size;rewrite add_zero in Tag.
 unfold declDeclares;rewrite decl_lookup_base,Tag,X64Words.eqb_refl,Pointers,Size,Count,Nat2Z.id.
 exact(info_vector_declares graph levels m lower base infos key name Stores Closed Key Vector).
Qed.
End AguaLDeclRowNames.
Print Assumptions AguaLDeclRowNames.ordinary_row_declares.
Print Assumptions AguaLDeclRowNames.inductive_row_declares.
