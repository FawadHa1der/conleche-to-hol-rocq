(** The literal declaration key is the source preparation key. An empty
    inductive vector selects the anonymous-name fallback, with no supplied key. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourcePrepareFront X64Words AguaL AguaLArenaMemory
 AguaLFrontNameMeaning AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry AguaLFrontDeclRichAssembly AguaLFrontDeclRowMeaning
 AguaLFrontDeclRowLifetime AguaLFrontInductiveRowMeaning AguaLFrontInductiveLiveRow AguaLFrontFullDeclarationRow
 AguaLDeclKey AguaLDeclRowNames AguaLDeclNamesVector AguaLDeclDecodedNames.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry
 AguaLFrontDeclRichAssembly AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime AguaLFrontInductiveRowMeaning AguaLFrontInductiveLiveRow
 AguaLFrontFullDeclarationRow AguaLDeclKey AguaLDeclRowNames AguaLDeclNamesVector AguaLDeclDecodedNames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDeclSourceKey.
Theorem ordinary_row_key levels m index declaration:
 LiveDeclarationRow levels m index declaration->
 exists key,declKeyRead m index=Some key/\FrontNameMeaning m key(SourcePrepareFront.key declaration).
Proof.
 intros[(cv & value & [Name [Params TypeMeaning]] & Form & Body)Slice].
 destruct(declaration_form_names cv value(nth 7(declarationRow m index)(W 0))
   (nth 0(declarationRow m index)(W 0))(nth 6(declarationRow m index)(W 0))declaration Form)as[Names Tag].
 cbn[declarationRow seq map nth]in Name,Tag;unfold declField in Name,Tag;rewrite add_zero in Tag.
 change(FrontNameMeaning m(readWord m(tier0 67)(add(declRowBase index)(W 1)))(cv_name cv))in Name.
 unfold declKeyRead;rewrite decl_lookup_base,Tag;exists(readWord m(tier0 67)(add(declRowBase index)(W 1))).
 split;[reflexivity|unfold SourcePrepareFront.key;rewrite Names;exact Name].
Qed.
Theorem inductive_row_key levels m index lower infos params:
 PermanentIndRow levels m index lower infos params->
 match declKeyRead m index with
 |Some key=>FrontNameMeaning m key(hd NAnon(map ci_name infos))
 |None=>infos=[]
 end.
Proof.
 intros(base & count & parameterWord & Row & Count & Params & Vector).
 assert(Tag:readWord m(tier0 67)(declField index 0)=W 6).
 { pose proof(f_equal(fun values=>nth 0 values(W 0))Row)as Cell;cbn[declarationRow seq map nth]in Cell;exact Cell. }
 assert(Pointers:readWord m(tier0 67)(declField index 2)=base).
 { pose proof(f_equal(fun values=>nth 2 values(W 0))Row)as Cell;cbn[declarationRow seq map nth]in Cell;exact Cell. }
 assert(Size:readWord m(tier0 67)(declField index 3)=count).
 { pose proof(f_equal(fun values=>nth 3 values(W 0))Row)as Cell;cbn[declarationRow seq map nth]in Cell;exact Cell. }
 unfold declField in Tag,Pointers,Size;rewrite add_zero in Tag.
 unfold declKeyRead;rewrite decl_lookup_base,Tag,X64Words.eqb_refl,Size,Pointers.
 destruct infos as[|info rest].
 - assert(Empty:X64Words.eqb count(W 0)=true)by(unfold X64Words.eqb;rewrite Count;reflexivity).
   rewrite Empty;reflexivity.
 - assert(Nonempty:X64Words.eqb count(W 0)=false)by(unfold X64Words.eqb;rewrite Count;reflexivity).
   rewrite Nonempty;cbn[map hd];exact(info_vector_first_name levels m lower base info rest Vector).
Qed.
Theorem full_row_key levels m index declaration:
 FullDeclarationRow levels m index declaration->
 match declKeyRead m index with
 |Some key=>FrontNameMeaning m key(SourcePrepareFront.key declaration)
 |None=>SourcePrepareFront.key declaration=NAnon
 end.
Proof.
 intros[Ordinary|(infos & params & lower & Decode & [Row Owned])].
 - destruct(ordinary_row_key levels m index declaration Ordinary)as(key & Read & Meaning);rewrite Read;exact Meaning.
 - pose proof(inductive_row_key levels m index lower infos params Row)as Key.
   unfold SourcePrepareFront.key;rewrite(decode_declaration_names declaration(DeclInd infos params)Decode);cbn[decl_names].
   destruct(declKeyRead m index);[exact Key|rewrite Key;reflexivity].
Qed.
End AguaLDeclSourceKey.
Print Assumptions AguaLDeclSourceKey.full_row_key.
