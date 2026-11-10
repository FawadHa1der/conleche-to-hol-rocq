(** Exact return-value assignment conversion: all return expressions retain
    their success or error, omitted result values become zero, and surplus
    expressions may be dropped only after the original safe-expression check. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLInlineShift AguaLInlineState AguaLInlineConvert AguaLInlineExitFacts AguaLInlineLowerFrame.
Import ListNotations X64Words AguaL AguaLInlineShift AguaLInlineState AguaLInlineConvert AguaLInlineExitFacts AguaLInlineLowerFrame.
Set Implicit Arguments.
Module AguaLInlineReturn.
Theorem ret_assign_shift_result o xs : forall es code p k s t,
  (forall x,In x xs -> x<o) -> Shifted o s t -> retAssign xs (map (shiftExpr o) es)=Some code ->
  step p k code t=match evalArgs es s with
    Ok vs=>Ok (Normal,setLocs t xs vs)|Error err=>Error err end.
Proof.
  induction xs as [|x xs IH]; intros es code p k s t Low Rel Converted.
  - cbn [retAssign] in Converted; rewrite safe_shift_args in Converted.
    destruct (forallb safeExpr es) eqn:Safe; [|discriminate].
    inversion Converted; subst code; destruct (safe_args_succeed es s Safe) as [vs Eval].
    rewrite Eval; reflexivity.
  - assert (X:x<o) by (apply Low; left; reflexivity).
    assert (Tail:forall y,In y xs -> y<o) by (intros y Member; apply Low; right; exact Member).
    destruct es as [|e es]; cbn [map retAssign] in Converted.
    + destruct (retAssign xs []) as [tail|] eqn:E; cbn [option_map] in Converted; [|discriminate].
      inversion Converted; subst code; cbn [step evalE bind evalArgs setLocs hd tl].
      exact (IH [] tail p k s (setLoc t x (W 0%Z)) Tail (shifted_lower_set (W 0%Z) X Rel) E).
    + destruct (retAssign xs (map (shiftExpr o) es)) as [tail|] eqn:E; cbn [option_map] in Converted; [|discriminate].
      inversion Converted; subst code; cbn [step]; rewrite (shift_expr_correct e Rel).
      cbn [evalArgs]; destruct (evalE e s) as [v|err] eqn:V; cbn [bind]; [|reflexivity].
      rewrite (IH es tail p k s (setLoc t x v) Tail (shifted_lower_set v X Rel) E).
      destruct (evalArgs es s); reflexivity.
Qed.
Print Assumptions ret_assign_shift_result.
End AguaLInlineReturn.
