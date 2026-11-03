(** Structural simulation of actual compileRegArgs. Earlier arguments are
    preserved by the computed shrinking register pool, not by an assumed
    parallel move or high-level calling primitive. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaL AguaLGenContract AguaLCompileContext AguaLCompileValues AguaLValueRefinement
  AguaLRegisterArgsFacts AguaLRegisterArgsContract.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaLGenContract AguaLCompileContext AguaLCompileValues AguaLValueRefinement
  AguaLRegisterArgsFacts AguaLRegisterArgsContract.
Set Implicit Arguments.
Module AguaLRegisterArgsCorrect.
Theorem compileRegArgs_correct c w l es : forall fr rs budget d vs,
  AguaL.evalArgs es l=AguaL.Ok vs -> RegArgsPre c w l d fr rs es budget ->
  Triple (compileRegArgs c fr rs es) (fun t=>t=d) (fun t=>RegArgsResult c d fr rs es vs t).
Proof.
  induction es as [|e es IH]; intros fr rs budget d vs Eval P.
  - cbn [AguaL.evalArgs] in Eval; inversion Eval; subst vs.
    destruct rs; cbn [compileRegArgs]; eapply triple_weaken with (Q:=fun t=>t=d);
      [intros t Eq; exact Eq| |apply triple_nil|intros t Eq; exact Eq| |apply triple_nil];
      intros t Eq; subst t; constructor; [apply full_refl|intros j v H; destruct j; discriminate|
        apply full_refl|intros j v H; destruct j; discriminate].
  - destruct rs as [|r rs]; [pose proof (rargs_length P); cbn [List.length] in H; lia|].
    cbn [AguaL.evalArgs] in Eval; destruct (AguaL.evalE e l) as [v|err] eqn:E; [|discriminate].
    cbn [AguaL.bind] in Eval; destruct (AguaL.evalArgs es l) as [values|err] eqn:Es; [|discriminate].
    cbn [AguaL.bind] in Eval; inversion Eval; subst vs; cbn [compileRegArgs].
    eapply triple_bind with (Q:=fun t=>ValueResult c d e r (without r fr) t v /\ Keeps d t).
    + eapply triple_keeps with (P:=fun t=>t=d); [reflexivity|eapply valInto_correct; [exact E|exact (rargs_head_pre P)]].
    + intros ds [V K]; eapply triple_weaken; [intros t Eq; exact Eq| |eapply IH;
        [reflexivity|exact (@rargs_tail_pre c w l d ds fr r rs e es budget v P V K)]].
      intros t Rest; pose proof (@rargs_value_frame c w l d ds fr r rs e es budget v P V) as F; constructor.
      * eapply full_trans_same; [exact F|].
        eapply full_weaken; [apply argument_regs_tail| |exact (rargs_frame Rest)].
        intros q Q; unfold regArgsMem in Q; rewrite (full_regs F RSP (rargs_stack_free P)) in Q; apply rargs_tail_mem,Q.
      * intros j u J; destruct j as [|j].
        -- cbn [nth_error] in J; inversion J; subst u; exists r; split; [reflexivity|].
           rewrite (full_regs (rargs_frame Rest) r); [exact (result_value V)|].
           apply argument_saved_free; [exact (rargs_distinct P)|exact (proj1 (rargs_reserved P r (or_introl eq_refl)))].
        -- cbn [nth_error] in J; destruct (rargs_values Rest j J) as [q [Q Value]]; exists q; split; [exact Q|exact Value].
Qed.
Print Assumptions compileRegArgs_correct.
End AguaLRegisterArgsCorrect.
