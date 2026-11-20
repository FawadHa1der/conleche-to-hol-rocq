(** Projection acceptance supplies actual name and expression lookups and
    proves the exact numeric projection index passed its NONE guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdGet AguaLFrontIdAccepted AguaLFirstCallAccepted AguaLFrontNodeProjCode AguaLFrontNodeProjRun.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdGet AguaLFrontIdAccepted AguaLFirstCallAccepted AguaLFrontNodeProjCode AguaLFrontNodeProjRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNodeProjAccepted.
Theorem node_proj_accepted p fuel name nameGet exprGet mkName na nc ns nf ea ec es ef s a b c values final:
 lookup p name=Some(exactNodeProj nameGet exprGet mkName)->
 lookup p nameGet=Some(exactFrontIdGet na nc(memoArray ns)nf)->lookup p nf=Some(exactMemoFind ns)->
 lookup p exprGet=Some(exactFrontIdGet ea ec(memoArray es)ef)->lookup p ef=Some(exactMemoFind es)->
 invoke p(exec p(Datatypes.S fuel))name[a;b;c]s=Ok(values,final)->
 a<>W 18446744073709551615 /\ b<>W 18446744073709551615 /\ c<>W 18446744073709551615 /\
 exists av cv returned,
 invoke p(exec p fuel)nameGet[a]s=Ok([av],s) /\ invoke p(exec p fuel)exprGet[c]s=Ok([cv],s) /\
 invoke p(exec p fuel)mkName[av;b;cv]s=Ok(returned,final) /\ values=[hd(W 0)returned].
Proof.
 intros Lookup NameGet NameFind ExprGet ExprFind Run.
 rewrite(node_proj_run p fuel name nameGet exprGet mkName s a b c Lookup)in Run;unfold nodeProjRun in Run.
 destruct(eqb b(W 18446744073709551615))eqn:AllowedB;[discriminate|];apply eqb_false in AllowedB.
 destruct(invoke p(exec p fuel)nameGet[a]s)as[[asv sa]|error]eqn:A;cbn[bind]in Run;[|discriminate].
 destruct(front_id_get_accepted p fuel nameGet na nc ns nf s a asv sa NameGet NameFind A)
 as[SA[AllowedA[av AV]]];subst sa asv.
 destruct(invoke p(exec p fuel)exprGet[c]s)as[[csv sc]|error]eqn:C;cbn[bind]in Run;[|discriminate].
 destruct(front_id_get_accepted p fuel exprGet ea ec es ef s c csv sc ExprGet ExprFind C)
 as[SC[AllowedC[cv CV]]];subst sc csv;cbn[hd]in Run.
 destruct(first_call_accepted _ values final Run)as[returned[Call Values]].
 split;[exact AllowedA|];split;[exact AllowedB|];split;[exact AllowedC|];exists av,cv,returned;repeat split;assumption.
Qed.
End AguaLFrontNodeProjAccepted.
Print Assumptions AguaLFrontNodeProjAccepted.node_proj_accepted.
