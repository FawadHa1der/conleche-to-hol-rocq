(** The real sort branch exposes its actual unchanged-state level getter,
    rejected sentinel, singleton child handle and actual sort-intern call. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode AguaLFrontIdGet
 AguaLFrontIdAccepted AguaLCallReframe AguaLFirstCallAccepted AguaLFrontExprNodeCode AguaLFrontExprNodeCalls AguaLFrontExprNodeRun.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode AguaLFrontIdGet
 AguaLFrontIdAccepted AguaLCallReframe AguaLFirstCallAccepted AguaLFrontExprNodeCode AguaLFrontExprNodeCalls AguaLFrontExprNodeRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontExprSortAccepted.
Theorem expr_node_sort_accepted p fuel name bvarName levelName sortName binName letName projName constName litName strName
 array counter schema finder s a b c values final:
 lookup p name=Some(exactExprNode bvarName levelName sortName binName letName projName constName litName strName)->
 lookup p levelName=Some(exactFrontIdGet array counter(memoArray schema)finder)->lookup p finder=Some(exactMemoFind schema)->
 invoke p(exec p(Datatypes.S fuel))name[W 9;a;b;c]s=Ok(values,final)->
 a<>W 18446744073709551615 /\ exists key returned,
 invoke p(exec p fuel)levelName[a]s=Ok([key],s) /\
 invoke p(exec p fuel)sortName[key]s=Ok(returned,final) /\ values=[hd(W 0)returned].
Proof.
 intros Lookup Get Find Run;rewrite(expr_node_run p fuel name bvarName levelName sortName binName letName projName constName litName strName(W 9)a b c s Lookup)in Run.
 change(exprSortRun p(exec p fuel)levelName sortName a s=Ok(values,final))in Run;unfold exprSortRun in Run.
 destruct(invoke p(exec p fuel)levelName[a]s)as[[rv after]|error]eqn:Read;cbn[bind]in Run;[|discriminate].
 destruct(front_id_get_accepted p fuel levelName array counter schema finder s a rv after Get Find Read)as[After[Allowed[key Values]]];subst after rv.
 cbn[hd]in Run;destruct(first_call_accepted _ values final Run)as[returned[Call Projection]].
 split;[exact Allowed|];exists key,returned;split;[reflexivity|];split;assumption.
Qed.
End AguaLFrontExprSortAccepted.
Print Assumptions AguaLFrontExprSortAccepted.expr_node_sort_accepted.
