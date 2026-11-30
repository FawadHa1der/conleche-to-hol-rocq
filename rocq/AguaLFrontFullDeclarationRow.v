(** A single live-row relation covers ordinary declarations and the complete
    decoded inductive block at the same original declaration-table index. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax AguaLFrontUtf8Declarations AguaLFrontDeclRowLifetime AguaLFrontInductiveLiveRow.
Import AguaLFrontUtf8Declarations AguaLFrontDeclRowLifetime AguaLFrontInductiveLiveRow.
Unset Implicit Arguments.
Module AguaLFrontFullDeclarationRow.
Definition FullDeclarationRow levels m index declaration:=
 LiveDeclarationRow levels m index declaration\/
 exists infos params lower,decodeDeclaration declaration=Some(DeclInd infos params)/\
 LivePermanentIndRow levels m index lower infos params.
Theorem full_declaration_ordinary levels m index declaration:
 LiveDeclarationRow levels m index declaration->FullDeclarationRow levels m index declaration.
Proof. intro Row;left;exact Row. Qed.
Theorem full_declaration_inductive levels m index declaration infos params lower:
 decodeDeclaration declaration=Some(DeclInd infos params)->LivePermanentIndRow levels m index lower infos params->
 FullDeclarationRow levels m index declaration.
Proof. intros Decode Row;right;exists infos,params,lower;split;assumption. Qed.
End AguaLFrontFullDeclarationRow.
Print Assumptions AguaLFrontFullDeclarationRow.full_declaration_inductive.
