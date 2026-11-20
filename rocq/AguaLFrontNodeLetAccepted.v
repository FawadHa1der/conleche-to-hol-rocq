(** Accepted let nodes provide every real input lookup and the actual
    three-handle constructor call, with numeric sentinels discharged. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdGet AguaLFrontIdAccepted AguaLFirstCallAccepted AguaLFrontNodeLetCode AguaLFrontNodeLetRun.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdGet AguaLFrontIdAccepted AguaLFirstCallAccepted AguaLFrontNodeLetCode AguaLFrontNodeLetRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNodeLetAccepted.
Theorem node_let_accepted p fuel name getName mkName array counter schema findName s a b c values final:
 lookup p name=Some(exactNodeLet getName mkName)->
 lookup p getName=Some(exactFrontIdGet array counter(memoArray schema)findName)->
 lookup p findName=Some(exactMemoFind schema)->
 invoke p(exec p(Datatypes.S fuel))name[a;b;c]s=Ok(values,final)->
 a<>W 18446744073709551615 /\ b<>W 18446744073709551615 /\ c<>W 18446744073709551615 /\
 exists av bv cv returned,
 invoke p(exec p fuel)getName[a]s=Ok([av],s) /\ invoke p(exec p fuel)getName[b]s=Ok([bv],s) /\
 invoke p(exec p fuel)getName[c]s=Ok([cv],s) /\
 invoke p(exec p fuel)mkName[av;bv;cv]s=Ok(returned,final) /\ values=[hd(W 0)returned].
Proof.
 intros Lookup Get Find Run;rewrite(node_let_run p fuel name getName mkName s a b c Lookup)in Run;unfold nodeLetRun in Run.
 destruct(invoke p(exec p fuel)getName[a]s)as[[asv sa]|error]eqn:A;cbn[bind]in Run;[|discriminate].
 destruct(front_id_get_accepted p fuel getName array counter schema findName s a asv sa Get Find A)
 as[SA[AllowedA[av AV]]];subst sa asv.
 destruct(invoke p(exec p fuel)getName[b]s)as[[bsv sb]|error]eqn:B;cbn[bind]in Run;[|discriminate].
 destruct(front_id_get_accepted p fuel getName array counter schema findName s b bsv sb Get Find B)
 as[SB[AllowedB[bv BV]]];subst sb bsv.
 destruct(invoke p(exec p fuel)getName[c]s)as[[csv sc]|error]eqn:C;cbn[bind]in Run;[|discriminate].
 destruct(front_id_get_accepted p fuel getName array counter schema findName s c csv sc Get Find C)
 as[SC[AllowedC[cv CV]]];subst sc csv;cbn[hd]in Run.
 destruct(first_call_accepted _ values final Run)as[returned[Call Values]].
 split;[exact AllowedA|];split;[exact AllowedB|];split;[exact AllowedC|];exists av,bv,cv,returned;repeat split;assumption.
Qed.
End AguaLFrontNodeLetAccepted.
Print Assumptions AguaLFrontNodeLetAccepted.node_let_accepted.
