(** Successful original declaration loading derives the actual name/type
    getter calls and parameter call, with no supplied child-call observations. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdGet AguaLFrontIdAccepted AguaLFrontDeclCvCode AguaLFrontDeclCvRun.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdGet AguaLFrontIdAccepted AguaLFrontDeclCvCode AguaLFrontDeclCvRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclCvAccepted.
Theorem decl_cv_accepted p fuel name nameGet nameFind exprGet exprFind paramPut s n ps ty values final:
 lookup p name=Some(exactDeclCv nameGet exprGet paramPut)->
 lookup p nameGet=Some(exactFrontIdGet 64(W 70)72 nameFind)->lookup p nameFind=Some(exactMemoFind(MemoSchema 72(W 64)))->
 lookup p exprGet=Some(exactFrontIdGet 66(W 72)74 exprFind)->lookup p exprFind=Some(exactMemoFind(MemoSchema 74(W 68)))->
 invoke p(exec p(Datatypes.S fuel))name[n;ps;ty]s=Ok(values,final)->
 n<>W 18446744073709551615 /\ty<>W 18446744073709551615 /\exists nh th pv,
 invoke p(exec p fuel)nameGet[n]s=Ok([nh],s) /\invoke p(exec p fuel)exprGet[ty]s=Ok([th],s) /\
 invoke p(exec p fuel)paramPut[ps]s=Ok(pv,final) /\values=[nh;th;hd(W 0)pv;hd(W 0)(tl pv)].
Proof.
 intros Lookup NG NF EG EF Run;rewrite(decl_cv_run p fuel name nameGet exprGet paramPut s n ps ty Lookup)in Run.
 unfold declCvRun in Run.
 destruct(invoke p(exec p fuel)nameGet[n]s)as[[nv sn]|error]eqn:N;cbn[bind]in Run;[|discriminate].
 destruct(front_id_get_accepted p fuel nameGet 64(W 70)(MemoSchema 72(W 64))nameFind s n nv sn NG NF N)
 as[SN[AllowedN[nh ValuesN]]];subst sn nv.
 destruct(invoke p(exec p fuel)exprGet[ty]s)as[[tv st]|error]eqn:T;cbn[bind]in Run;[|discriminate].
 destruct(front_id_get_accepted p fuel exprGet 66(W 72)(MemoSchema 74(W 68))exprFind s ty tv st EG EF T)
 as[ST[AllowedT[th ValuesT]]];subst st tv.
 destruct(invoke p(exec p fuel)paramPut[ps]s)as[[pv sp]|error]eqn:P;cbn[bind]in Run;[|discriminate].
 injection Run as Values Final;subst values final.
 split;[exact AllowedN|split;[exact AllowedT|exists nh,th,pv;repeat split;assumption||reflexivity]].
Qed.
End AguaLFrontDeclCvAccepted.
Print Assumptions AguaLFrontDeclCvAccepted.decl_cv_accepted.
