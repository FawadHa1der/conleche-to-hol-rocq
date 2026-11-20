(** Actual expression dispatch reaches the real let/projection wrapper after
    all source-ID reads. The projection index remains a numeric word. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCallReframe AguaLFirstCallAccepted AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdGet AguaLFrontExprNodeCode AguaLFrontExprNodeRun AguaLFrontNodeLetCode AguaLFrontNodeLetAccepted AguaLFrontNodeProjCode AguaLFrontNodeProjAccepted AguaLArenaTripleExprLayout.
Import ListNotations X64Words AguaL AguaLCallReframe AguaLFirstCallAccepted AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdGet AguaLFrontExprNodeCode AguaLFrontExprNodeRun AguaLFrontNodeLetCode AguaLFrontNodeLetAccepted AguaLFrontNodeProjCode AguaLFrontNodeProjAccepted AguaLArenaTripleExprLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontExprTripleAccepted.
Definition tripleName kind(letName projName:string):=match kind with TLet=>letName|TProj=>projName end.
Definition tripleSourceTag kind:=match kind with TLet=>W 13|TProj=>W 14 end.
Definition triplePersistentBase kind:=match kind with TLet=>W 469762048|TProj=>W 603979776 end.
Definition tripleScratchBase kind:=match kind with TLet=>W 2617245696|TProj=>W 2751463424 end.
Definition tripleMkTotal kind:=match kind with TLet=>16%nat|TProj=>10%nat end.
Definition tripleMkKeep kind:=match kind with TLet=>7%nat|TProj=>5%nat end.
Definition TripleSourceReads kind p fuel nameGet exprGet s a b c av bv cv:=
 invoke p(exec p fuel)(tripleName kind exprGet nameGet)[a]s=Ok([av],s) /\
 (match kind with TLet=>invoke p(exec p fuel)exprGet[b]s=Ok([bv],s)|TProj=>bv=b end) /\
 invoke p(exec p fuel)exprGet[c]s=Ok([cv],s).
Local Opaque U W invoke exec.
Theorem expr_node_triple_accepted kind p fuel name bvarName levelName sortName binName letName projName constName litName strName
 nameGet exprGet mkLet mkProj na nc ns nf ea ec es ef s a b c values final:
 lookup p name=Some(exactExprNode bvarName levelName sortName binName letName projName constName litName strName)->
 lookup p letName=Some(exactNodeLet exprGet mkLet)->lookup p projName=Some(exactNodeProj nameGet exprGet mkProj)->
 lookup p nameGet=Some(exactFrontIdGet na nc(memoArray ns)nf)->lookup p nf=Some(exactMemoFind ns)->
 lookup p exprGet=Some(exactFrontIdGet ea ec(memoArray es)ef)->lookup p ef=Some(exactMemoFind es)->
 invoke p(exec p fuel)name[tripleSourceTag kind;a;b;c]s=Ok(values,final)->
 a<>W 18446744073709551615 /\b<>W 18446744073709551615 /\c<>W 18446744073709551615 /\
 exists childFuel av bv cv returned,TripleSourceReads kind p childFuel nameGet exprGet s a b c av bv cv /\
 invoke p(exec p childFuel)(tripleName kind mkLet mkProj)[av;bv;cv]s=Ok(returned,final) /\values=[hd(W 0)returned].
Proof.
 intros Node Let Proj NameGet NameFind ExprGet ExprFind Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 rewrite(expr_node_run p fuel name bvarName levelName sortName binName letName projName constName litName strName(tripleSourceTag kind)a b c s Node)in Run.
 assert(Dispatch:exprNodeRun p(exec p fuel)bvarName levelName sortName binName letName projName constName litName strName(tripleSourceTag kind)a b c s=
 firstCallResult(invoke p(exec p fuel)(tripleName kind letName projName)[a;b;c]s))by(destruct kind;reflexivity).
 rewrite Dispatch in Run;destruct(first_call_accepted _ values final Run)as[nodeValues[Child Projection]].
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Child)|].
 destruct kind.
 - destruct(node_let_accepted p fuel letName exprGet mkLet ea ec es ef s a b c nodeValues final Let ExprGet ExprFind Child)
   as[A[B[C[av[bv[cv[returned[ReadA[ReadB[ReadC[Call Values]]]]]]]]]]].
   split;[exact A|];split;[exact B|];split;[exact C|];exists fuel,av,bv,cv,returned;split.
   + split;[exact ReadA|];split;assumption.
   + split;[exact Call|];rewrite Values in Projection;exact Projection.
 - destruct(node_proj_accepted p fuel projName nameGet exprGet mkProj na nc ns nf ea ec es ef s a b c nodeValues final Proj NameGet NameFind ExprGet ExprFind Child)
   as[A[B[C[av[cv[returned[ReadA[ReadC[Call Values]]]]]]]]].
   split;[exact A|];split;[exact B|];split;[exact C|];exists fuel,av,b,cv,returned;split.
   + split;[exact ReadA|];split;[reflexivity|exact ReadC].
   + split;[exact Call|];rewrite Values in Projection;exact Projection.
Qed.
End AguaLFrontExprTripleAccepted.
Print Assumptions AguaLFrontExprTripleAccepted.expr_node_triple_accepted.
