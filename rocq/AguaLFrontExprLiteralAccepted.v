(** Both exact literal dispatch branches expose their real node invocation;
    neither branch depends on the unused numeric payload register. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCallReframe AguaLFirstCallAccepted AguaLFrontExprNodeCode AguaLFrontExprNodeRun.
Import ListNotations X64Words AguaL AguaLCallReframe AguaLFirstCallAccepted AguaLFrontExprNodeCode AguaLFrontExprNodeRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontExprLiteralAccepted.
Theorem expr_node_literal_accepted (stringKind:bool) p fuel name bvarName levelName sortName binName letName projName constName litName strName s a b c values final:
 lookup p name=Some(exactExprNode bvarName levelName sortName binName letName projName constName litName strName)->
 invoke p(exec p(Datatypes.S fuel))name[if stringKind then W 17 else W 16;a;b;c]s=Ok(values,final)->
 exists returned,invoke p(exec p fuel)(if stringKind then strName else litName)[b;c]s=Ok(returned,final) /\values=[hd(W 0)returned].
Proof.
 intros Lookup Run;rewrite(expr_node_run p fuel name bvarName levelName sortName binName letName projName constName litName strName(if stringKind then W 17 else W 16)a b c s Lookup)in Run.
 destruct stringKind.
 - change(firstCallResult(invoke p(exec p fuel)strName[b;c]s)=Ok(values,final))in Run;exact(first_call_accepted _ values final Run).
 - change(firstCallResult(invoke p(exec p fuel)litName[b;c]s)=Ok(values,final))in Run;exact(first_call_accepted _ values final Run).
Qed.
End AguaLFrontExprLiteralAccepted.
Print Assumptions AguaLFrontExprLiteralAccepted.expr_node_literal_accepted.
