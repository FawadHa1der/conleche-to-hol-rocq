(** A successful source literal comparison of the exact body length
    identifies the entire raw string body, not only a prefix. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Scan ScanTypes ScanCursorLiteral.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module AguaLFrontDeclLiteralSlice.
Lemma strip_prefix_exact prefix input rest:
 Scan.stripBytes prefix input=Some rest->firstn(List.length prefix)input=prefix.
Proof.
 revert input rest;induction prefix as[|c prefix IH];intros input rest Read;[reflexivity|].
 destruct input as[|d input];[discriminate|];cbn[Scan.stripBytes]in Read.
 destruct(Nat.eqb c d)eqn:Head;[|discriminate];apply Nat.eqb_eq in Head;subst d.
 cbn[firstn List.length];f_equal;eapply IH;exact Read.
Qed.
Theorem literal_exact_slice b i literal:
 ScanCursorLiteral.matchLit b i literal 0=true->firstn(List.length literal)(skipn i b)=literal.
Proof.
 rewrite ScanCursorLiteral.matchLit_list;cbn[skipn].
 destruct(Scan.stripBytes literal(skipn i b))as[rest|]eqn:Read;[|discriminate].
 intro;exact(strip_prefix_exact literal(skipn i b)rest Read).
Qed.
End AguaLFrontDeclLiteralSlice.
Print Assumptions AguaLFrontDeclLiteralSlice.literal_exact_slice.
