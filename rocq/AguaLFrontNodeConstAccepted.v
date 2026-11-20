(** Accepted constants expose their real name lookup, list loader and
    list/constant intern calls, including the checked list handle bound. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdGet AguaLFrontIdAccepted AguaLFirstCallAccepted AguaLFrontNodeConstCode AguaLFrontNodeConstRun.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdGet AguaLFrontIdAccepted AguaLFirstCallAccepted AguaLFrontNodeConstCode AguaLFrontNodeConstRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNodeConstAccepted.
Theorem node_const_accepted p fuel name nameGet listPut listIntern constName array counter schema finder s a b values final:
 lookup p name=Some(exactNodeConst nameGet listPut listIntern constName)->
 lookup p nameGet=Some(exactFrontIdGet array counter(memoArray schema)finder)->lookup p finder=Some(exactMemoFind schema)->
 invoke p(exec p(Datatypes.S fuel))name[a;b]s=Ok(values,final)->
 a<>W 18446744073709551615 /\ exists nv pv sp lv sl returned,
 invoke p(exec p fuel)nameGet[a]s=Ok([nv],s) /\
 invoke p(exec p fuel)listPut[b]s=Ok(pv,sp) /\
 invoke p(exec p fuel)listIntern[hd(W 0)pv;hd(W 0)(tl pv)]sp=Ok(lv,sl) /\
 U(hd(W 0)lv)<4294967296 /\
 invoke p(exec p fuel)constName[nv;hd(W 0)lv]sl=Ok(returned,final) /\ values=[hd(W 0)returned].
Proof.
 intros Lookup Get Find Run;rewrite(node_const_run p fuel name nameGet listPut listIntern constName s a b Lookup)in Run.
 unfold nodeConstRun in Run.
 destruct(invoke p(exec p fuel)nameGet[a]s)as[[nsv sn]|error]eqn:N;cbn[bind]in Run;[|discriminate].
 destruct(front_id_get_accepted p fuel nameGet array counter schema finder s a nsv sn Get Find N)
 as[SN[Allowed[nv NV]]];subst sn nsv.
 destruct(invoke p(exec p fuel)listPut[b]s)as[[pv sp]|error]eqn:P;cbn[bind]in Run;[|discriminate].
 destruct(invoke p(exec p fuel)listIntern[hd(W 0)pv;hd(W 0)(tl pv)]sp)as[[lv sl]|error]eqn:L;cbn[bind]in Run;[|discriminate].
 destruct(U(W 4294967296)<=?U(hd(W 0)lv))eqn:Bound;[discriminate|].
 apply Z.leb_gt in Bound;change(U(hd(W 0)lv)<4294967296)in Bound;cbn[hd]in Run.
 destruct(first_call_accepted _ values final Run)as[returned[Call Values]].
 split;[exact Allowed|];exists nv,pv,sp,lv,sl,returned;repeat split;assumption.
Qed.
End AguaLFrontNodeConstAccepted.
Print Assumptions AguaLFrontNodeConstAccepted.node_const_accepted.
