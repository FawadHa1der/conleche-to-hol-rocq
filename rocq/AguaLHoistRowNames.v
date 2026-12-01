(** Complete installed rows identify exactly the source names traversed by
    the original ordinary or inductive hoist_names branch. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning
 AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry AguaLFrontDeclRichAssembly AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime
 AguaLFrontInductiveRowMeaning AguaLFrontInductiveLiveRow AguaLFrontFullDeclarationRow
 AguaLDeclNameSequence AguaLDeclNamesVector AguaLDeclRowNames AguaLDeclDecodedNames.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning
 AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry AguaLFrontDeclRichAssembly AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime
 AguaLFrontInductiveRowMeaning AguaLFrontInductiveLiveRow AguaLFrontFullDeclarationRow
 AguaLDeclNameSequence AguaLDeclNamesVector AguaLDeclRowNames AguaLDeclDecodedNames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistRowNames.
Definition RowNames m base names:=
 (X64Words.eqb(readWord m(tier0 67)base)(W 6)=false/\
 exists name,names=[name]/\FrontNameMeaning m(readWord m(tier0 67)(add base(W 1)))name)\/
 (readWord m(tier0 67)base=W 6/\
 U(readWord m(tier0 67)(add base(W 3)))=Z.of_nat(List.length names)/\
 DeclNameSequence m(readWord m(tier0 67)(add base(W 2)))(W 0)names).
Theorem source_row levels m row declaration:
 FullDeclarationRow levels m row declaration->RowNames m(declRowBase row)(decl_names declaration).
Proof.
 intros[[(cv & value & [Name [Params TypeMeaning]] & Form & Body)Slice]|(infos & params & lower & Decode & [Row Owned])].
 - left;destruct(declaration_form_names cv value(nth 7(declarationRow m row)(W 0))
   (nth 0(declarationRow m row)(W 0))(nth 6(declarationRow m row)(W 0))declaration Form)as[Names Tag].
   cbn[declarationRow seq map nth]in Name,Tag;unfold declField in Name,Tag;rewrite add_zero in Tag.
   split;[exact Tag|exists(cv_name cv);split;[exact Names|exact Name]].
 - right;destruct Row as(base & count & parameterWord & Row & Count & Params & Vector).
   assert(Tag:readWord m(tier0 67)(declField row 0)=W 6).
   { pose proof(f_equal(fun values=>nth 0 values(W 0))Row)as Cell;cbn[declarationRow seq map nth]in Cell;exact Cell. }
   assert(Pointers:readWord m(tier0 67)(declField row 2)=base).
   { pose proof(f_equal(fun values=>nth 2 values(W 0))Row)as Cell;cbn[declarationRow seq map nth]in Cell;exact Cell. }
   assert(Size:readWord m(tier0 67)(declField row 3)=count).
   { pose proof(f_equal(fun values=>nth 3 values(W 0))Row)as Cell;cbn[declarationRow seq map nth]in Cell;exact Cell. }
   unfold declField in Tag,Pointers,Size;rewrite add_zero in Tag.
   rewrite(decode_declaration_names declaration(DeclInd infos params)Decode);cbn[decl_names].
   split;[exact Tag|split;[rewrite Size,map_length;exact Count|]].
   rewrite Pointers;exact(info_vector_names_sequence levels m lower base infos Vector).
Qed.
End AguaLHoistRowNames.
Print Assumptions AguaLHoistRowNames.source_row.
