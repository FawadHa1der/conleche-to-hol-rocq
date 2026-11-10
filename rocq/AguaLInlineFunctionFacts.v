(** Function-body selection and name/parameter preservation for exact rounds,
    including the frame-size fallback that leaves a function unchanged. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import AguaL AguaLInlineBounds AguaLInlinePass.
Import ListNotations AguaL AguaLInlineBounds AguaLInlinePass.
Set Implicit Arguments.
Module AguaLInlineFunctionFacts.
Definition SubEnvironment (selected env:environment) := forall f fd,selected f=Some fd -> env f=Some fd.
Theorem inline_stmt_empty c o : inlineStmt (fun _=>None) o c=c.
Proof. induction c; cbn [inlineStmt]; rewrite ?IHc,?IHc1,?IHc2; reflexivity. Qed.
Theorem inline_function_body env fd : exists selected o,
  SubEnvironment selected env /\ stmtBound (body fd)<=o /\
  body (inlineFunction env fd)=inlineStmt selected o (body fd) /\ nparams (inlineFunction env fd)=nparams fd.
Proof.
  unfold inlineFunction; destruct (8*AguaLTemps.AguaLTemps.frameWords (enlargedFunction env fd)+8 <? AguaLCompilerWF.AguaLCompilerWF.maxOff)%nat.
  - exists env,(Nat.max (nlocals fd) (stmtBound (body fd))); split; [intros f gd H; exact H|].
    split; [apply Nat.le_max_r|split; reflexivity].
  - exists (fun _=>None),(stmtBound (body fd)); split; [intros f gd H; discriminate|].
    split; [apply Nat.le_refl|split; [symmetry; apply inline_stmt_empty|reflexivity]].
Qed.
Theorem inline_function_arity env fd : nparams (inlineFunction env fd)=nparams fd.
Proof. destruct (inline_function_body env fd) as [selected [o [_ [_ [_ Arity]]]]]; exact Arity. Qed.
Lemma lookup_function_map env p f : lookup (map (fun entry=>(fst entry,inlineFunction env (snd entry))) p) f=
  option_map (inlineFunction env) (lookup p f).
Proof.
  induction p as [|[g fd] p IH]; [reflexivity|]; cbn [map fst snd lookup].
  destruct (String.eqb f g); [reflexivity|exact IH].
Qed.
Theorem inline_round_lookup threshold tree p f : lookup (inlineRound threshold tree p) f=
  option_map (inlineFunction (environmentOf threshold tree p)) (lookup p f).
Proof. unfold inlineRound; apply lookup_function_map. Qed.
Theorem index_tree_from_map (F:fundecl->fundecl) p i :
  indexTreeFrom i (map (fun entry=>(fst entry,F (snd entry))) p)=indexTreeFrom i p.
Proof.
  revert i; induction p as [|[f fd] p IH]; intro i; [reflexivity|].
  cbn [indexTreeFrom map fst snd]; rewrite IH; reflexivity.
Qed.
Theorem index_tree_round threshold tree p : indexTree (inlineRound threshold tree p)=indexTree p.
Proof. unfold indexTree,inlineRound; apply index_tree_from_map. Qed.
Print Assumptions inline_function_body.
End AguaLInlineFunctionFacts.
