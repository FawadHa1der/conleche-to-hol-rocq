(** depsWorker's actual nextFine.modifyGet returns the old count and
    increments it. Arbitrary interleavings claim every earlier fine
    chunk exactly once at the protocol's real release points. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory
 SourceTypedRefAtomic SourceTypedRefRestrictedHistory SourceSchedulerCountCalls.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyFineClaims.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module R:=SourceTypedRefRestrictedHistory.
Module A:=SourceTypedRefAtomic.
Module C:=SourceSchedulerCountCalls.
Definition increment c:=(c,S c).
Definition run owner(ref:C.Ref):=A.run nat nat owner(H.ModifyGet increment)ref.
Theorem complete owner cursor ref:C.Ready cursor ref->exists out,
 run owner ref=Some(out,inr cursor) /\ C.Ready(S cursor)out.
Proof.
 intros[Good[Cell Quiet]];destruct(A.complete_good nat nat owner(H.ModifyGet increment)ref cursor Good Cell Quiet)
 as[out[result[events[Run[Trace[Reply[Valid[Stored All]]]]]]]].
 cbn[A.answer increment fst snd]in Reply,Valid,Stored;subst result.
 exists out;split;[exact Run|split;[exact Valid|split;assumption]].
Qed.
Fixpoint claims(events:list(P.Event nat nat)):=match events with
 |[]=>[]|P.Modify _ _ answer _::rest=>answer::claims rest|_::rest=>claims rest end.
Theorem observed start events finish:H.Observations nat nat start events finish->
 Forall(R.AllowedEvent increment)events->
 claims events=seq start(length(claims events)) /\ finish=start+length(claims events).
Proof.
 intro Trace;induction Trace as[v|v event mid events out Seen Rest IH];intro All.
 - cbn[claims length seq];split;[reflexivity|lia].
 - inversion All as[|ev tail EventOk AllRest];subst ev tail.
   destruct(IH AllRest)as[Sequence Finish];destruct event as[|w read|w old answer next|w old next];
    cbn[P.Observe R.AllowedEvent claims]in Seen,EventOk|-*.
   + subst mid;split;assumption.
   + destruct Seen as[Read Next];subst mid;split;assumption.
   + destruct Seen as[Old Next];subst old mid;unfold increment in EventOk;injection EventOk as Reply Value;subst answer next.
     cbn[length seq];split;[f_equal;exact Sequence|lia].
   + contradiction.
Qed.
Theorem initialized events out:R.Runs increment(P.initial 0)events out->
 P.Good(length(claims events))out /\ claims events=seq 0(length(claims events)) /\ NoDup(claims events).
Proof.
 intro Run;destruct(R.initialized increment 0 events out Run)as[value[Seen[Good[Safe All]]]].
 destruct(observed 0 events value Seen All)as[Sequence Final];cbn[Nat.add]in Final;subst value.
 split;[exact Good|split;[exact Sequence|rewrite Sequence;apply seq_NoDup]].
Qed.
Theorem covered events out size:R.Runs increment(P.initial 0)events out->size<=length(claims events)->
 forall chunk,chunk<size->In chunk(claims events).
Proof.
 intros Run Count chunk Inside;destruct(initialized events out Run)as[Good[Sequence Distinct]].
 rewrite Sequence;apply in_seq;lia.
Qed.
End SourceDependencyFineClaims.
Print Assumptions SourceDependencyFineClaims.initialized.
