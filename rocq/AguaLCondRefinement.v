(** Complete compileC result correspondence with concrete branch destinations
    and bounds-error exits, through optimized and fallback expression code. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64FullFrame X64BranchHoare X64ExitHoare AguaL AguaLGenContract AguaLGenErrorContract
  AguaLCompileCond AguaLCondContract AguaLCondCorrect AguaLCondErrors AguaLBoundsOnly.
Import ListNotations X64FullFrame X64BranchHoare X64ExitHoare AguaLGenErrorContract
  AguaLCompileCond AguaLCondContract AguaLCondCorrect AguaLCondErrors AguaLBoundsOnly.
Module AguaLCondRefinement.
Theorem compileC_refines c w l condition fn path dst fr pol target k budget d :
  Pre c w l d condition dst fr k budget -> Analysis c l ->
  match AguaL.evalC condition l with
  | AguaL.Ok value=>BranchTriple (compileC c fn (dst::fr) path condition pol target k) target (Bool.eqb value pol)
      (fun t=>t=d) (fun t=>FullFrame (AguaLGenContract.allowed dst fr) (regionOf c d condition k) d t)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\
      Exits (compileC c fn (dst::fr) path condition pol target k) "ca_error"%string (fun t=>t=d)
  end.
Proof.
  intros P A; destruct (AguaL.evalC condition l) as [value|err] eqn:E.
  - exact (@compileC_correct c w l condition fn path dst fr pol target k budget d value E P).
  - split; [eapply evalC_error_is_bounds; exact E|exact (@compileC_error_correct c w l condition fn path dst fr pol target k budget d err E P A)].
Qed.
Print Assumptions compileC_refines.
End AguaLCondRefinement.
