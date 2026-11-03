(** Full result correspondence of the actual gen computation. Every emitted
    code fragment either yields the source word or reaches the actual bounds
    error label. NoCode uses compileE's separately proved complete fallback. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import X64Hoare X64RegFrame X64ExitHoare AguaL AguaLExprFacts AguaLGen
  AguaLGenContract AguaLGenCorrect AguaLGenErrorContract AguaLGenErrors AguaLBoundsOnly.
Import X64Hoare X64RegFrame X64ExitHoare AguaLExprFacts AguaLGen AguaLGenContract
  AguaLGenCorrect AguaLGenErrorContract AguaLGenErrors AguaLBoundsOnly.
Module AguaLGenRefinement.
Theorem gen_refines c w l e dst fr d code : gen c e dst fr=Some code ->
  Pre c w l d e dst fr -> Layouts (core c) e -> Analysis c l ->
  match AguaL.evalE e l with
  | AguaL.Ok value=>Triple code (fun t=>t=d) (fun t=>RegValue (allowed dst fr) d t dst value)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ Exits code "ca_error"%string (fun t=>t=d)
  end.
Proof.
  intros G P L A; destruct (AguaL.evalE e l) as [value|err] eqn:E.
  - exact (@gen_correct c w l e L dst fr d value code G E P).
  - split; [eapply evalE_error_is_bounds; exact E|exact (@gen_error_correct c w l e dst fr d code err G E P L A)].
Qed.
Print Assumptions gen_refines.
End AguaLGenRefinement.
