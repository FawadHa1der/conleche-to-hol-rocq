(** Accepted binary nodes supply both actual table reads, their exact
    non-sentinel IDs and the real selected constructor execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdGet AguaLFrontIdAccepted AguaLFirstCallAccepted AguaLFrontNodeBinCode AguaLFrontNodeBinRun.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdGet AguaLFrontIdAccepted AguaLFirstCallAccepted AguaLFrontNodeBinCode AguaLFrontNodeBinRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNodeBinAccepted.
Theorem node_bin_accepted p fuel name getName appName lamName forallName array counter schema findName s tag a b values final:
 lookup p name=Some(exactNodeBin getName appName lamName forallName)->
 lookup p getName=Some(exactFrontIdGet array counter(memoArray schema)findName)->
 lookup p findName=Some(exactMemoFind schema)->
 invoke p(exec p(Datatypes.S fuel))name[tag;a;b]s=Ok(values,final)->
 a<>W 18446744073709551615 /\ b<>W 18446744073709551615 /\ exists av bv returned,
 invoke p(exec p fuel)getName[a]s=Ok([av],s) /\
 invoke p(exec p fuel)getName[b]s=Ok([bv],s) /\
 invoke p(exec p fuel)(nodeBinConstructor appName lamName forallName tag)[av;bv]s=Ok(returned,final) /\
 values=[hd(W 0)returned].
Proof.
 intros Lookup Get Find Run;rewrite(node_bin_run p fuel name getName appName lamName forallName s tag a b Lookup)in Run.
 unfold nodeBinRun in Run.
 destruct(invoke p(exec p fuel)getName[a]s)as[[asv sa]|error]eqn:A;cbn[bind]in Run;[|discriminate].
 destruct(front_id_get_accepted p fuel getName array counter schema findName s a asv sa Get Find A)
 as[SA[AllowedA[av AV]]];subst sa asv.
 destruct(invoke p(exec p fuel)getName[b]s)as[[bsv sb]|error]eqn:B;cbn[bind]in Run;[|discriminate].
 destruct(front_id_get_accepted p fuel getName array counter schema findName s b bsv sb Get Find B)
 as[SB[AllowedB[bv BV]]];subst sb bsv;cbn[hd]in Run.
 destruct(first_call_accepted _ values final Run)as[returned[Call Values]].
 split;[exact AllowedA|];split;[exact AllowedB|];exists av,bv,returned;repeat split;assumption.
Qed.
End AguaLFrontNodeBinAccepted.
Print Assumptions AguaLFrontNodeBinAccepted.node_bin_accepted.
