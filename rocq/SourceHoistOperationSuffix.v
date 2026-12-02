(** Exact suffix equations for the original outer operation traversal. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceHoistTargets.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistOperationSuffix.
Lemma selected (declarations:list Declaration) index declaration:
 nth_error declarations index=Some declaration->
 skipn index declarations=declaration::skipn(Datatypes.S index)declarations.
Proof.
 revert declarations;induction index as[|index IH];intros[|head rest]Found;cbn in *;try discriminate.
 - injection Found as Same;subst;reflexivity.
 - exact(IH rest Found).
Qed.
Theorem finished declarations index target:
 (List.length declarations<=index)%nat->
 SourceHoistTargets.scan declarations index(skipn index declarations)target=target.
Proof. intro Done;rewrite skipn_all2 by exact Done;reflexivity. Qed.
Theorem step declarations index declaration target:
 nth_error declarations index=Some declaration->
 SourceHoistTargets.scan declarations index(skipn index declarations)target=
 SourceHoistTargets.scan declarations(Datatypes.S index)(skipn(Datatypes.S index)declarations)
  (SourceHoistTargets.record declarations index target declaration).
Proof. intro Found;rewrite(selected declarations index declaration Found);reflexivity. Qed.
End SourceHoistOperationSuffix.
Print Assumptions SourceHoistOperationSuffix.step.
