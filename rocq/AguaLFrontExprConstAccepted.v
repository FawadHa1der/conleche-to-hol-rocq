(** The exact constant branch supplies its actual node_const invocation;
    the caller's first-result projection retains its width guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCallReframe AguaLFirstCallAccepted
 AguaLFrontExprNodeCode AguaLFrontExprNodeRun.
Import ListNotations X64Words AguaL AguaLCallReframe AguaLFirstCallAccepted
 AguaLFrontExprNodeCode AguaLFrontExprNodeRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontExprConstAccepted.
Theorem expr_node_const_accepted p fuel name bvarName levelName sortName binName letName projName constName litName strName s a b c values final:
 lookup p name=Some(exactExprNode bvarName levelName sortName binName letName projName constName litName strName)->
 invoke p(exec p(Datatypes.S fuel))name[W 15;a;b;c]s=Ok(values,final)->
 exists returned,invoke p(exec p fuel)constName[a;b]s=Ok(returned,final) /\values=[hd(W 0)returned].
Proof.
 intros Lookup Run;rewrite(expr_node_run p fuel name bvarName levelName sortName binName letName projName constName litName strName(W 15)a b c s Lookup)in Run.
 change(firstCallResult(invoke p(exec p fuel)constName[a;b]s)=Ok(values,final))in Run.
 exact(first_call_accepted _ values final Run).
Qed.
End AguaLFrontExprConstAccepted.
Print Assumptions AguaLFrontExprConstAccepted.expr_node_const_accepted.
