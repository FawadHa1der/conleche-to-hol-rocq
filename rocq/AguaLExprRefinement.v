(** Total result correspondence for the exact compileE definition: successful
    values are produced in RAX with the proved temporary frame; source bounds
    failures reach ca_error. This theorem includes all expression constructors
    and every compileE selector. It is not a theorem about gen or statements. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import X64Hoare X64Frames X64ExitHoare AguaL AguaLCompileExpr
  AguaLExprContract AguaLExprCorrect AguaLExprErrors AguaLBoundsOnly.
Import X64Hoare X64Frames X64ExitHoare AguaLCompileExpr AguaLExprContract
  AguaLExprCorrect AguaLExprErrors AguaLBoundsOnly.
Module AguaLExprRefinement.
Theorem compileE_refines ctx w l e k budget d : Pre ctx w l d e k budget ->
  match AguaL.evalE e l with
  | AguaL.Ok value=>Triple (compileE ctx e k) (fun t=>t=d)
      (fun t=>ValueFrame (footprint ctx d e k) d t value)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits (compileE ctx e k) "ca_error"%string (fun t=>t=d)
  end.
Proof.
  intro P; destruct (AguaL.evalE e l) as [value|err] eqn:E.
  - exact (@compileE_correct ctx w l e k budget d value E P).
  - split; [eapply evalE_error_is_bounds; exact E|exact (@compileE_error_correct ctx w l e k budget d err E P)].
Qed.
Print Assumptions compileE_refines.
End AguaLExprRefinement.
