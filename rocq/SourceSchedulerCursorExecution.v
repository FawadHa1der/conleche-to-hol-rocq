(** Completed actual cursor claims, by any sequence of worker owners,
    deliver exactly the proven non-overlapping source block partition.
    These are call-boundary executions; overlapping native calls still
    require the separate atomic-history/platform refinement. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerCursorCalls SourceSchedulerCursorPartition SourceSchedulerCountCalls SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCursorExecution.
Module C:=SourceSchedulerCursorCalls.
Module P:=SourceSchedulerCursorPartition.
Module R:=SourceSchedulerCountCalls.
Fixpoint run n owners ref:=match owners with
 |[]=>Some(ref,[])
 |owner::rest=>match C.run n owner ref with
  |None=>None|Some(next,lo,hi)=>match run n rest next with
   |None=>None|Some(out,records)=>Some(out,seq lo(hi-lo)++records)end end end.
Theorem complete n owners:forall cursor ref,R.Ready cursor ref->exists out,
 run n owners ref=Some(out,P.records n(length owners)cursor) /\ R.Ready(P.finish n(length owners)cursor)out.
Proof.
 induction owners as[|owner rest IH];intros cursor ref Ready.
 - exists ref;split;[reflexivity|exact Ready].
 - destruct(C.complete n owner cursor ref Ready)as[next[Call Valid]].
   destruct(IH(C.next n cursor)next Valid)as[out[Run After]].
   exists out;split;[cbn[run];rewrite Call,Run;reflexivity|exact After].
Qed.
Theorem no_duplicate n owners out records:run n owners(SourceTypedRefProtocol.initial 0)=Some(out,records)->NoDup records.
Proof.
 intro Run;destruct(complete n owners 0(SourceTypedRefProtocol.initial 0)(R.initial 0))as[next[Computed Ready]].
 rewrite Run in Computed;injection Computed as Equal Same;subst records;apply P.no_duplicate;apply Nat.le_0_l.
Qed.
Theorem complete_coverage n owners:n<=length owners->exists out,
 run n owners(SourceTypedRefProtocol.initial 0)=Some(out,seq 0 n) /\ R.Ready n out.
Proof.
 intro Enough;destruct(complete n owners 0(SourceTypedRefProtocol.initial 0)(R.initial 0))as[out[Computed Ready]].
 rewrite(P.covers n(length owners)Enough)in Computed.
 rewrite(P.ends n(length owners)0(Nat.le_0_l n))in Ready;[exists out;split;assumption|rewrite Nat.sub_0_r;exact Enough].
Qed.
End SourceSchedulerCursorExecution.
Print Assumptions SourceSchedulerCursorExecution.no_duplicate.
Print Assumptions SourceSchedulerCursorExecution.complete_coverage.
