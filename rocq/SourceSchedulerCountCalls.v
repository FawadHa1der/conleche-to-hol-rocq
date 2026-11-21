(** The scheduler's decCount executes the actual modifyGet protocol.
    Its reply tests the decremented Nat, including saturated subtraction
    at zero; no positivity premise is smuggled into the implementation. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefAtomic.
Unset Implicit Arguments.
Module SourceSchedulerCountCalls.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module C:=SourceTypedRefAtomic.
Definition Ref:=P.State nat nat.
Definition Ready value(s:Ref):=P.Good value s /\ P.cell s=Some value /\ C.AllQuiet nat nat s.
Definition decrement c:=(c-1,c-1).
Definition run w(s:Ref):option(Ref*bool):=match C.run nat nat w(H.ModifyGet decrement)s with
 |Some(out,inr value)=>Some(out,value=?0)|_=>None end.
Theorem initial value:Ready value(P.initial value).
Proof. split;[apply P.initial_good|split;[reflexivity|intro;left;reflexivity]]. Qed.
Theorem complete w value s:Ready value s->exists out,
 run w s=Some(out,(value-1)=?0) /\ Ready(value-1)out.
Proof.
 intros[Good[Cell Quiet]];destruct(C.complete_good nat nat w(H.ModifyGet decrement)s value Good Cell Quiet)
 as[out[result[events[Run[Trace[Reply[Valid[Stored All]]]]]]]].
 cbn[C.answer decrement fst snd]in Reply,Valid,Stored;subst result.
 exists out;split;[unfold run;rewrite Run;reflexivity|split;[exact Valid|split;assumption]].
Qed.
End SourceSchedulerCountCalls.
Print Assumptions SourceSchedulerCountCalls.complete.
