(** Error simulation for the optimized generator. Analysis requires equality
    with the actual selector computation plus source bounds facts; it contains
    no generated-code behavior or refinement premise. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64RegisterExit AguaL AguaLExprFacts AguaLGen AguaLGenContract
  AguaLBce AguaLBceFacts AguaLBceConnect.
Import X64 X64RegisterExit AguaLExprFacts AguaLGen AguaLGenContract AguaLBce AguaLBceFacts AguaLBceConnect.
Set Implicit Arguments.
Module AguaLGenFramedErrorContract.
Definition Analysis c l := exists core minimum table fa,
  c=analyzed core minimum table fa /\ FHolds fa l /\ MinimumFacts c l.
Definition FramedErrorCorrect c w l e := forall dst fr d code err,
  gen c e dst fr=Some code -> AguaL.evalE e l=AguaL.Error err ->
  Pre c w l d e dst fr -> Layouts (core c) e -> Analysis c l ->
  RegExits code "ca_error"%string (allowed dst fr) d.
End AguaLGenFramedErrorContract.
