(** Error simulation for the optimized generator. Analysis requires equality
    with the actual selector computation plus source bounds facts; it contains
    no generated-code behavior or refinement premise. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64ExitHoare AguaL AguaLExprFacts AguaLGen AguaLGenContract
  AguaLBce AguaLBceFacts AguaLBceConnect.
Import X64 X64ExitHoare AguaLExprFacts AguaLGen AguaLGenContract AguaLBce AguaLBceFacts AguaLBceConnect.
Set Implicit Arguments.
Module AguaLGenErrorContract.
Definition Analysis c l := exists core minimum table fa,
  c=analyzed core minimum table fa /\ FHolds fa l /\ MinimumFacts c l.
Definition ErrorCorrect c w l e := forall dst fr d code err,
  gen c e dst fr=Some code -> AguaL.evalE e l=AguaL.Error err ->
  Pre c w l d e dst fr -> Layouts (core c) e -> Analysis c l ->
  Exits code "ca_error"%string (fun t=>t=d).
End AguaLGenErrorContract.
