(** Complete ordinary and inductive declaration rows derive their physical
    expression groups and the complete source dependency reference list. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry
 AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime AguaLFrontInductiveRowMeaning AguaLFrontInductiveLiveRow
 AguaLFrontFullDeclarationRow AguaLDeclRowNames SourceUsedConstantsSequence SourceUsedConstantsDeclarations
 SourceUsedConstantsDecoded AguaLHoistOrdinaryKeys AguaLHoistBlockReadback AguaLHoistKeyGroups AguaLHoistDepsKeys.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry
 AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime AguaLFrontInductiveRowMeaning AguaLFrontInductiveLiveRow
 AguaLFrontFullDeclarationRow AguaLDeclRowNames SourceUsedConstantsSequence SourceUsedConstantsDeclarations AguaLHoistDepsKeys.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistDepsReadback.
Theorem source levels m row declaration:FullDeclarationRow levels m row declaration->
 exists groups expressions,Selected m(declRowBase row)groups/\
 Forall2(Forall2(FullExpressionReadback levels m))groups expressions/\
 referencesMany(List.concat expressions)=referencesMany(declarationExpressions declaration).
Proof.
 intros[Ordinary|(infos & params & lower & Decode & [Row Owned])].
 - pose proof(AguaLHoistOrdinaryKeys.row levels m row declaration Ordinary)as Readbacks.
   destruct Ordinary as[(cv & value & [Name[Params TypeRead]] & Form & Body)Slice].
   destruct(declaration_form_names cv value(nth 7(declarationRow m row)(W 0))
    (nth 0(declarationRow m row)(W 0))(nth 6(declarationRow m row)(W 0))declaration Form)as[Names Tag].
   cbn[declarationRow seq map nth]in Tag;unfold declField in Tag;rewrite add_zero in Tag.
   exists[AguaLHoistOrdinaryKeys.ordinaryKeys m(declRowBase row)],[declarationExpressions declaration];split.
   + left;split;[exact Tag|reflexivity].
   + split;[constructor;[exact Readbacks|constructor]|cbn[List.concat];rewrite app_nil_r;reflexivity].
 - destruct Row as(base & count & parameterWord & Row & Count & Params & Vector).
   assert(Tag:readWord m(tier0 67)(declField row 0)=W 6).
   { pose proof(f_equal(fun values=>nth 0 values(W 0))Row)as Cell;cbn[declarationRow seq map nth]in Cell;exact Cell. }
   assert(Pointers:readWord m(tier0 67)(declField row 2)=base).
   { pose proof(f_equal(fun values=>nth 2 values(W 0))Row)as Cell;cbn[declarationRow seq map nth]in Cell;exact Cell. }
   assert(Size:readWord m(tier0 67)(declField row 3)=count).
   { pose proof(f_equal(fun values=>nth 3 values(W 0))Row)as Cell;cbn[declarationRow seq map nth]in Cell;exact Cell. }
   unfold declField in Tag,Pointers,Size;rewrite add_zero in Tag.
   assert(Fits:Z.of_nat(List.length infos)<wordModulus)by(rewrite <-Count;exact(proj2(U_range count))).
   destruct(AguaLHoistBlockReadback.vector levels m lower base infos Vector Fits)
   as[groups[expressions[Keys[Length[Readbacks References]]]]].
   exists groups,expressions;split.
   + right;split;[exact Tag|rewrite Pointers,Size,Length;split;[symmetry;exact Count|exact Keys]].
   + split;[exact Readbacks|].
     rewrite(AguaLHoistKeyGroups.references_groups expressions infos References).
     exact(SourceUsedConstantsDecoded.declaration declaration(DeclInd infos params)Decode).
Qed.
End AguaLHoistDepsReadback.
Print Assumptions AguaLHoistDepsReadback.source.
