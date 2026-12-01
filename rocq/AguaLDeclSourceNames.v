(** Complete live declaration rows give the same membership decision as the
    original source preparation pass, including decoded inductive blocks. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourcePrepareFront X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationArena AguaLFrontInductiveLiveRow
 AguaLDeclDeclares AguaLPrepFindFirst AguaLDeclRowNames AguaLDeclDecodedNames.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationArena AguaLFrontInductiveLiveRow
 AguaLDeclDeclares AguaLPrepFindFirst AguaLDeclRowNames AguaLDeclDecodedNames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDeclSourceNames.
Theorem full_row_declares graph levels m index declaration key name:
 NameStores graph m->nameScratchOpen graph=false->FrontNameMeaning m key name->
 FullDeclarationRow levels m index declaration->
 declDeclares m index key=SourcePrepareFront.declares name declaration.
Proof.
 intros Stores Closed Key[Ordinary|(infos & params & lower & Decode & [Row Owned])];unfold SourcePrepareFront.declares.
 - exact(ordinary_row_declares graph levels m index declaration key name Stores Closed Key Ordinary).
 - rewrite(decode_declaration_names declaration(DeclInd infos params)Decode);cbn[decl_names].
   exact(inductive_row_declares graph levels m index lower infos params key name Stores Closed Key Row).
Qed.
Theorem full_arena_word_row levels m declarations index:
 FullDeclarationArena levels m declarations->U index<U(fullDeclarationCount m)->
 exists declaration,nth_error declarations(Z.to_nat(U index))=Some declaration/\FullDeclarationRow levels m index declaration.
Proof.
 intros[Count Rows]Inside.
 assert(Bound:(Z.to_nat(U index)<List.length declarations)%nat).
 { apply Nat2Z.inj_lt;rewrite Z2Nat.id by exact(proj1(U_range index));rewrite <-Count;exact Inside. }
 destruct(nth_error declarations(Z.to_nat(U index)))as[declaration|]eqn:Found.
 - exists declaration;split;[reflexivity|].
   pose proof(Rows(Z.to_nat(U index))declaration Found)as Row.
   rewrite Z2Nat.id in Row by exact(proj1(U_range index));rewrite W_U in Row;exact Row.
 - apply nth_error_None in Found;lia.
Qed.
Definition sourcePrepCandidate m used name declarations index:=
 X64Words.eqb(readWord m(tier0 200)(add used index))(W 0)&&
 match nth_error declarations(Z.to_nat(U index))with
 |Some declaration=>SourcePrepareFront.declares name declaration
 |None=>false
 end.
Theorem full_arena_candidate graph levels m declarations used key name index:
 NameStores graph m->nameScratchOpen graph=false->FrontNameMeaning m key name->
 FullDeclarationArena levels m declarations->U index<U(fullDeclarationCount m)->
 prepCandidate m used key index=sourcePrepCandidate m used name declarations index.
Proof.
 intros Stores Closed Key Arena Inside;destruct(full_arena_word_row levels m declarations index Arena Inside)as(declaration & Found & Row).
 unfold prepCandidate,sourcePrepCandidate;rewrite Found,(full_row_declares graph levels m index declaration key name Stores Closed Key Row);reflexivity.
Qed.
End AguaLDeclSourceNames.
Print Assumptions AguaLDeclSourceNames.full_row_declares.
Print Assumptions AguaLDeclSourceNames.full_arena_candidate.
