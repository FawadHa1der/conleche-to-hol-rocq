(** Checked ktopQ execution refines its exact physical placement model;
    an out-of-bounds store cannot satisfy the successful-run premise. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaGrowMarks AguaLArenaGrowPlaceCode.
Import X64Words X64CompilerBin AguaL AguaLArenaGrowMarks AguaLArenaGrowPlaceCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowPlaceStep.
Local Opaque U W add mul.
Theorem top_place_success p k sa s r t : step p k (topPlace sa) s=Ok (r,t) ->
  r=Normal /\ t=topPlaceState sa s.
Proof.
  intro Run; unfold topPlace in Run; cbn [step evalC evalE evalCmp evalBin growSlotAddress bind] in Run.
  unfold topPlaceState; destruct (U (locals s 7)<=?U (locals s 14)) eqn:Free; cbn [bind] in Run.
  - repeat match type of Run with context[if bound ?i ?xs then _ else _] =>
      destruct (bound i xs) eqn:?; cbn [bind setHeap heap locals] in Run; try discriminate end.
    injection Run as Signal State; split; symmetry; assumption.
  - destruct (eqb (locals s 12) (locals s 3)) eqn:Same; cbn [bind] in Run.
    + injection Run as Signal State; split; symmetry; assumption.
    + destruct (bound (add (locals s 5) (mul (locals s 3) (W 2)))
        (words (heap s) (tierA sa (locals s 0)))) eqn:Bound; cbn [bind] in Run; [|discriminate].
      rewrite mark_range_run in Run; injection Run as Signal State; split; symmetry; assumption.
Qed.
Print Assumptions top_place_success.
End AguaLArenaGrowPlaceStep.
