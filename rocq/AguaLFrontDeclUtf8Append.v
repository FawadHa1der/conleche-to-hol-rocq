(** Appending the exact hydrated declaration preserves the complete
    raw-byte to rich-Unicode state interpretation and declaration order. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC
 AguaLFrontUtf8Declarations AguaLFrontUtf8State.
Import ListNotations ScanTypes AguaLFrontUtf8Declarations AguaLFrontUtf8State.
Unset Implicit Arguments.
Module AguaLFrontDeclUtf8Append.
Definition appendDeclaration st declaration:=
 mkStateD(st_names st)(st_levels st)(st_exprs st)(st_decls st++[declaration]).
Theorem append_declaration_utf8 raw rich declaration decoded:
 Utf8State raw rich->decodeDeclaration declaration=Some decoded->
 Utf8State(appendDeclaration raw declaration)(appendDeclaration rich decoded).
Proof.
 intros[Names Levels Exprs Decls]Decode;constructor;cbn[appendDeclaration st_names st_levels st_exprs st_decls];try assumption.
 apply Forall2_app;[exact Decls|constructor;[exact Decode|constructor]].
Qed.
Theorem append_declaration_rich rich record declaration:
 ExportC.declOf(ExportC.stateLk rich)record=inr declaration->
 ExportC.applyLine rich(LRDecl record)=inr(appendDeclaration rich declaration).
Proof. intro Read;cbn[ExportC.applyLine];rewrite Read;reflexivity. Qed.
End AguaLFrontDeclUtf8Append.
Print Assumptions AguaLFrontDeclUtf8Append.append_declaration_utf8.
