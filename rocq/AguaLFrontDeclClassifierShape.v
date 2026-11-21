(** Successful original classification fixes the stored row kind and its
    exact accepted safety, quotient and reducibility metadata. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLFrontDeclKindAccepted.
Import ListNotations X64Words AguaLFrontDeclKindAccepted.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclClassifierShape.
Local Opaque U W.
Local Ltac codes :=
 change(U(W 20))with 20 in *;change(U(W 21))with 21 in *;
 change(U(W 22))with 22 in *;change(U(W 23))with 23 in *;
 change(U(W 24))with 24 in *;change(U(W 0))with 0 in *;
 change(U(W 1))with 1 in *.
Theorem decl_classifier_axiom hint height flags values:
 DeclKindAccepted(W 20)hint height flags values->values=[W 1;W 0]/\flags=W 0.
Proof. intro Accepted;destruct Accepted;codes;try lia;split;[reflexivity|apply U_injective;assumption]. Qed.
Theorem decl_classifier_definition hint height flags values:
 DeclKindAccepted(W 21)hint height flags values->
 values=[W 2;hint]/\flags=W 1/\1<=U hint<=3/\(U hint=3->height<>W 18446744073709551615).
Proof.
 intro Accepted;destruct Accepted;codes;try lia.
 split;[reflexivity|split;[apply U_injective;assumption|split;[assumption|]]].
 intros Regular Same;subst height;change(U(W 18446744073709551615))with 18446744073709551615 in *.
 match goal with H:(U hint=3->_)|-False=>exact(H Regular eq_refl)end.
Qed.
Theorem decl_classifier_theorem hint height flags values:
 DeclKindAccepted(W 22)hint height flags values->values=[W 3;W 0].
Proof. intro Accepted;destruct Accepted;codes;try lia;reflexivity. Qed.
Theorem decl_classifier_opaque hint height flags values:
 DeclKindAccepted(W 23)hint height flags values->values=[W 4;W 0]/\flags=W 0.
Proof. intro Accepted;destruct Accepted;codes;try lia;split;[reflexivity|apply U_injective;assumption]. Qed.
Theorem decl_classifier_quotient hint height flags values:
 DeclKindAccepted(W 24)hint height flags values->values=[W 5;flags]/\1<=U flags<=4.
Proof. intro Accepted;destruct Accepted;codes;try lia;split;[reflexivity|assumption]. Qed.
End AguaLFrontDeclClassifierShape.
Print Assumptions AguaLFrontDeclClassifierShape.decl_classifier_definition.
