(** Exact source diagnostic for nonstandard axioms, including the apparent
    native tactic read from the input name. Name rendering, including its
    escaping and truncation, is the same checked display implementation. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import Syntax DisplayName ScanTypes.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticAxiomText.
Definition text:=ScanTypes.bytes.
Definition nativeTactic n:option(list nat):=match n with
 |NStr(NStr(NStr _ marker)tac)ax=>
 if list_eq_dec Nat.eq_dec marker(text("_native"%string))then
 match ax with 97::120::_=>Some(if list_eq_dec Nat.eq_dec tac(text("decide"%string))then
 text("decide +native"%string)else DisplayName.render(NStr NAnon tac))|_=>None end else None
 |_=>None end.
Definition nonstandard n:=text("non-standard axiom ("%string)++DisplayName.render n++
 match nativeTactic n with
 |Some tac=>text("), apparently added by the `"%string)++tac++text("` tactic; con-leche does not support such axioms at the moment"%string)
 |None=>text("); con-leche does not support such axioms at the moment"%string)end.
Theorem native_decide parent suffix:nativeTactic(NStr(NStr(NStr parent(text("_native"%string)))(text("decide"%string)))(97::120::suffix))=Some(text("decide +native"%string)).
Proof. reflexivity. Qed.
Theorem anonymous:nonstandard NAnon=text("non-standard axiom ([anonymous]); con-leche does not support such axioms at the moment"%string).
Proof. reflexivity. Qed.
End SourceDiagnosticAxiomText.
Print Assumptions SourceDiagnosticAxiomText.native_decide.
