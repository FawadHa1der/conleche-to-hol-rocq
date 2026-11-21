(** The ownership controller's record effects are actual typed source
    tryTake/store calls through the indexed array. This constructs the
    reference executions instead of assuming their boolean replies. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallRecordState SourceInstallRecordArray SourceInstallClaimOwnership.
Unset Implicit Arguments.
Module SourceInstallOwnershipRefs.
Module R:=SourceInstallRecordState.
Module A:=SourceInstallRecordArray.
Module O:=SourceInstallClaimOwnership.
Section Payload.
Context(V:Type).
Definition claim owner key owners refs:=match owners owner with
 |Some _=>None|None=>match A.take V owner refs key with
   |None=>None|Some(next,answer)=>Some(next,(if answer then O.replace owners owner(Some key)else owners),answer)end end.
Definition finish owner q owners refs:=match owners owner with
 |None=>None|Some key=>match A.store V owner refs key q with
   |None=>None|Some next=>Some(next,O.replace owners owner None,key)end end.
Theorem claimed owner key state out answer refs:
 O.claim V owner key state=Some(out,answer)->A.Ready V(O.values V state)refs->exists next,
 claim owner key(O.owners V state)refs=Some(next,O.owners V out,answer) /\ A.Ready V(O.values V out)next.
Proof.
 intros Run Ready;unfold O.claim in Run;unfold claim.
 destruct(O.owners V state owner)as[held|]eqn:Owner;[discriminate|].
 destruct(A.take_complete V owner(O.values V state)refs key Ready)as[next[Call Good]].
 destruct(R.tryTake V(O.values V state)key)as[won values]eqn:Take;cbn[fst snd]in Call,Good.
 injection Run as Out Answer;subst out answer;cbn[O.values O.owners];rewrite Call;exists next;split;[reflexivity|exact Good].
Qed.
Theorem finished owner q state out key refs:
 O.finish V owner q state=Some(out,key)->A.Ready V(O.values V state)refs->exists next,
 finish owner q(O.owners V state)refs=Some(next,O.owners V out,key) /\ A.Ready V(O.values V out)next.
Proof.
 intros Run Ready;unfold O.finish in Run;unfold finish.
 destruct(O.owners V state owner)as[actual|]eqn:Owner;[|discriminate].
 injection Run as Out Key;subst out actual;cbn[O.values O.owners].
 destruct(A.store_complete V owner(O.values V state)refs key q Ready)as[next[Call Good]].
 rewrite Call;exists next;split;[reflexivity|exact Good].
Qed.
End Payload.
End SourceInstallOwnershipRefs.
Print Assumptions SourceInstallOwnershipRefs.claimed.
Print Assumptions SourceInstallOwnershipRefs.finished.
