(** The actual leaf head fixes its read-back name, universe arguments and
    parameter prefix. Member and ancestor coordinates cannot overlap. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import Syntax BlockPositivity CallLeafReadback.
Unset Implicit Arguments.
Module SourceCallOriginUnique.
Import BlockPositivity.
Theorem checked:forall ctx prog leaf n us pre n' us' pre',
  CallLeafReadback.Origin ctx prog leaf n us pre->
  CallLeafReadback.Origin ctx prog leaf n' us' pre'->n=n' /\us=us' /\pre=pre'.
Proof.
  intros ctx prog leaf n us pre n' us' pre' first second.
  destruct first;destruct second;
    match goal with a:getAppFn leaf=_,b:getAppFn leaf=_|-_=>rewrite a in b;inversion b;subst end;
    try lia;try(repeat split;reflexivity).
  match goal with a:nth_error _ _=Some _,b:nth_error _ _=Some _|-_=>rewrite a in b;inversion b;subst end.
  repeat split;reflexivity.
Qed.
End SourceCallOriginUnique.
Print Assumptions SourceCallOriginUnique.checked.
