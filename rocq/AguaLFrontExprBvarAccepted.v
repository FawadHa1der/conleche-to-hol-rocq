(** The real expr_node bvar branch supplies its actual intern call and
    proves that the parsed numeric argument passed the NONE guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCallReframe AguaLFirstCallAccepted AguaLFrontExprNodeCode AguaLFrontExprNodeRun.
Import ListNotations X64Words AguaL AguaLCallReframe AguaLFirstCallAccepted AguaLFrontExprNodeCode AguaLFrontExprNodeRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontExprBvarAccepted.
Theorem expr_node_bvar_accepted p fuel name bvarName levelName sortName binName letName projName constName litName strName s a b c values final:
 lookup p name=Some(exactExprNode bvarName levelName sortName binName letName projName constName litName strName)->
 invoke p(exec p(Datatypes.S fuel))name[W 8;a;b;c]s=Ok(values,final)->
 a<>W 18446744073709551615 /\ exists returned,
 invoke p(exec p fuel)bvarName[a]s=Ok(returned,final) /\ values=[hd(W 0)returned].
Proof.
 intros Lookup Run;rewrite(expr_node_run p fuel name bvarName levelName sortName binName letName projName constName litName strName(W 8)a b c s Lookup)in Run.
 change((if eqb a(W 18446744073709551615)then Error(Aborted(W 580))else firstCallResult(invoke p(exec p fuel)bvarName[a]s))=Ok(values,final))in Run.
 destruct(eqb a(W 18446744073709551615))eqn:Allowed;[discriminate|].
 split;[apply eqb_false;exact Allowed|apply first_call_accepted;exact Run].
Qed.
End AguaLFrontExprBvarAccepted.
Print Assumptions AguaLFrontExprBvarAccepted.expr_node_bvar_accepted.
