(** Both actual binary source-ID reads and the selected actual packed intern
    call are extracted from the successful expr_node execution itself. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCallReframe AguaLFirstCallAccepted AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdGet AguaLFrontExprNodeCode AguaLFrontExprNodeRun AguaLFrontNodeBinCode AguaLFrontNodeBinAccepted
 AguaLArenaExprPackedUpdate AguaLFrontPackedDispatch.
Import ListNotations X64Words AguaL AguaLCallReframe AguaLFirstCallAccepted AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdGet AguaLFrontExprNodeCode AguaLFrontExprNodeRun AguaLFrontNodeBinCode AguaLFrontNodeBinAccepted
 AguaLArenaExprPackedUpdate AguaLFrontPackedDispatch.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontExprPackedAccepted.
Local Opaque U W invoke exec.
Theorem expr_node_packed_accepted k p fuel name bvarName levelName sortName binName letName projName constName litName strName
 getName appName lamName forallName array counter schema findName s a b c values final:
 lookup p name=Some(exactExprNode bvarName levelName sortName binName letName projName constName litName strName)->
 lookup p binName=Some(exactNodeBin getName appName lamName forallName)->
 lookup p getName=Some(exactFrontIdGet array counter(memoArray schema)findName)->
 lookup p findName=Some(exactMemoFind schema)->
 invoke p(exec p fuel)name[packedSourceTag k;a;b;c]s=Ok(values,final)->
 a<>W 18446744073709551615 /\ b<>W 18446744073709551615 /\ exists childFuel av bv returned,
 invoke p(exec p childFuel)getName[a]s=Ok([av],s) /\
 invoke p(exec p childFuel)getName[b]s=Ok([bv],s) /\
 invoke p(exec p childFuel)(packedConstructorName k appName lamName forallName)[av;bv]s=Ok(returned,final) /\
 values=[hd(W 0)returned].
Proof.
 intros Node Bin Get Find Run;destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 rewrite(expr_node_run p fuel name bvarName levelName sortName binName letName projName constName litName strName(packedSourceTag k)a b c s Node)in Run.
 assert(Dispatch:exprNodeRun p(exec p fuel)bvarName levelName sortName binName letName projName constName litName strName(packedSourceTag k)a b c s=
 firstCallResult(invoke p(exec p fuel)binName[packedSourceTag k;a;b]s))by(destruct k;reflexivity).
 rewrite Dispatch in Run;destruct(first_call_accepted _ values final Run)as[binValues[BinRun Projection]].
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ BinRun)|].
 destruct(node_bin_accepted p fuel binName getName appName lamName forallName array counter schema findName s(packedSourceTag k)a b binValues final
 Bin Get Find BinRun)as[A[B[av[bv[returned[GetA[GetB[Intern Values]]]]]]]].
 split;[exact A|];split;[exact B|];exists fuel,av,bv,returned;split;[exact GetA|];split;[exact GetB|];split.
 - rewrite <-packed_constructor_selected;exact Intern.
 - rewrite Values in Projection;exact Projection.
Qed.
End AguaLFrontExprPackedAccepted.
Print Assumptions AguaLFrontExprPackedAccepted.expr_node_packed_accepted.
