(** Real expression freshness is extracted from accepted apply_expr, then
    proved observational and non-sentinel by the actual sparse finder. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdFresh AguaLFrontApplyExprCode AguaLFrontApplyExprAccepted.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdFresh AguaLFrontApplyExprCode AguaLFrontApplyExprAccepted.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyExprFresh.
Theorem expr_apply_fresh p fuel name freshName nodeName putName counter schema findName s tag index a b c returned final:
 lookup p name=Some(exactApplyExpr freshName nodeName putName)->
 lookup p freshName=Some(exactFrontIdFresh counter findName)->
 lookup p findName=Some(exactMemoFind schema)->
 invoke p(exec p(Datatypes.S fuel))name[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\ index<>W 18446744073709551615 /\
 invoke p(exec p fuel)freshName[index]s=Ok([W 0],s) /\
 exists nodeValues afterNode putValues,
 invoke p(exec p fuel)nodeName[tag;a;b;c]s=Ok(nodeValues,afterNode) /\
 U(hd(W 0)nodeValues)<4294967296 /\
 invoke p(exec p fuel)putName[index;hd(W 0)nodeValues]afterNode=Ok(putValues,final).
Proof.
 intros Lookup Fresh Find Run.
 destruct(expr_apply_accepted p fuel name freshName nodeName putName s tag index a b c returned final Lookup Run)
 as[Return[freshValues[afterFresh[nodeValues[afterNode[putValues[FreshRun[Node[Bound Put]]]]]]]]].
 destruct(front_id_fresh_invoke p fuel freshName counter schema findName s index freshValues afterFresh Fresh Find FreshRun)
 as[Values[State[Outside[Allowed Miss]]]];subst freshValues afterFresh.
 split;[exact Return|];split;[exact Allowed|];split;[exact FreshRun|].
 exists nodeValues,afterNode,putValues;repeat split;assumption.
Qed.
End AguaLFrontApplyExprFresh.
Print Assumptions AguaLFrontApplyExprFresh.expr_apply_fresh.
