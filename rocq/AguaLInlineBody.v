(** Exact inlBody from the pinned upstream leaf inliner. Zeroing, argument
    evaluation, converted exits and the fall-through result assignments are
    executable source statements, rather than semantic assumptions. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLDefAssign AguaLInlineShift AguaLInlineConvert.
Import ListNotations X64Words AguaL AguaLDefAssign AguaLInlineShift AguaLInlineConvert.
Set Implicit Arguments.
Module AguaLInlineBody.
Definition inlineBody o fd xs args :=
  if Nat.eqb (List.length args) (nparams fd) then
    optionBind (retAssign xs []) (fun fallback=>
      option_map (fun converted=>Seq (zeroStmt o (needZero (nparams fd) (body fd)))
        (Seq (paramStmt o 0 args) converted)) (convert o xs (body fd) fallback))
  else None.
Fixpoint defaultAssignment xs := match xs with
| []=>Skip|x::xs=>Seq (Assign x (Const (W 0%Z))) (defaultAssignment xs) end.
Theorem ret_assign_empty xs : retAssign xs []=Some (defaultAssignment xs).
Proof. induction xs; cbn [retAssign defaultAssignment]; [reflexivity|rewrite IHxs; reflexivity]. Qed.
Theorem default_assignment_step p k xs s : step p k (defaultAssignment xs) s=Ok (Normal,setLocs s xs []).
Proof. revert s; induction xs; intro s; [reflexivity|cbn [defaultAssignment step evalE bind setLocs hd tl]; apply IHxs]. Qed.
Lemma eval_args_length es s vs : evalArgs es s=Ok vs -> List.length vs=List.length es.
Proof.
  revert vs; induction es as [|e es IH]; intros vs Eval; cbn [evalArgs] in Eval.
  - inversion Eval; reflexivity.
  - destruct (evalE e s) as [v|err]; cbn [bind] in Eval; [|discriminate].
    destruct (evalArgs es s) as [tail|err] eqn:Tail; cbn [bind] in Eval; [|discriminate].
    inversion Eval; subst vs; cbn [List.length]; f_equal; apply IH; reflexivity.
Qed.
Print Assumptions default_assignment_step.
End AguaLInlineBody.
