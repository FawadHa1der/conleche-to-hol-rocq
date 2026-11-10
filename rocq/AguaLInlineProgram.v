(** Complete exact multi-round inliner refinement. Every non-exhausted
    target run is reproduced by the original source with one extra unit
    of interpreter fuel per round. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import AguaL AguaLInlinePass AguaLInlineFunctionFacts AguaLInlineRun.
Import ListNotations AguaL AguaLInlinePass AguaLInlineFunctionFacts AguaLInlineRun.
Set Implicit Arguments.
Module AguaLInlineProgram.
Theorem inline_program_run_ref threshold tree rounds p n f vs m : indexTree p=Some tree ->
  RunRef (run p (n+rounds) f vs m) (run (inlineProgram threshold tree rounds p) n f vs m).
Proof.
  revert p; induction rounds as [|rounds IH]; intros p Built.
  - rewrite Nat.add_0_r; apply run_ref_refl.
  - cbn [inlineProgram]; rewrite Nat.add_succ_r.
    eapply run_ref_trans; [apply inline_round_run_ref; exact Built|].
    apply IH; rewrite index_tree_round; exact Built.
Qed.
Theorem inline_program_success threshold tree rounds p n f vs m values finalHeap : indexTree p=Some tree ->
  run (inlineProgram threshold tree rounds p) n f vs m=Ok (values,finalHeap) ->
  run p (n+rounds) f vs m=Ok (values,finalHeap).
Proof. intros Built Run; pose proof (@inline_program_run_ref threshold tree rounds p n f vs m Built) as R.
  rewrite Run in R; exact R. Qed.
Theorem inline_program_error threshold tree rounds p n f vs m err : indexTree p=Some tree -> err<>OutOfFuel ->
  run (inlineProgram threshold tree rounds p) n f vs m=Error err -> run p (n+rounds) f vs m=Error err.
Proof. intros Built NotFuel Run; pose proof (@inline_program_run_ref threshold tree rounds p n f vs m Built) as R.
  rewrite Run in R; destruct err; [contradiction|exact R|exact R|exact R]. Qed.
Print Assumptions inline_program_run_ref.
Print Assumptions inline_program_success.
End AguaLInlineProgram.
