(** Completed literal enqueue calls contain exactly the source tree/count,
    unlock and notification sequence. These trace shapes will be interpreted
    by the actual interleaved raw-reference caller machine. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceDeferredCallerProgram.
Import ListNotations SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceDeferredCallerTraceShapes.
Lemma returned answer events out:Runs(Return answer)events out->events=[] /\ out=Return answer.
Proof.
 intro Run;inversion Run as[p|p event mid tail last One Rest];subst.
 - split;reflexivity.
 - inversion One.
Qed.
Theorem notify_exact amount answer events result:Runs(notify amount(Return answer))events(Return result)->
 events=repeat Notified amount /\ result=answer.
Proof.
 revert events result;induction amount as[|amount IH];intros events result Run.
 - destruct(returned answer events(Return result)Run)as[Events Result];injection Result as Same;split;assumption.
 - cbn[notify]in Run;inversion Run as[p|p event mid tail last One Rest];subst.
   inversion One;subst;destruct(IH _ _ Rest)as[Events Result];split;[cbn[repeat];rewrite Events;reflexivity|exact Result].
Qed.
Theorem enqueue_exact records answer notices events result:Runs(enqueue records answer notices)events(Return result)->
 events=[Locked;Inserted records;Added(length records);Unlocked]++repeat Notified notices /\ result=answer.
Proof.
 unfold enqueue;intro Run.
 inversion Run as[p|p event mid tail last One Rest];subst;inversion One;subst.
 inversion Rest as[p1|p1 event1 mid1 tail1 last1 One1 Rest1];subst;inversion One1;subst.
 inversion Rest1 as[p2|p2 event2 mid2 tail2 last2 One2 Rest2];subst;inversion One2;subst.
 inversion Rest2 as[p3|p3 event3 mid3 tail3 last3 One3 Rest3];subst;inversion One3;subst.
 destruct(notify_exact notices answer _ result Rest3)as[Events Result];split;[rewrite Events;reflexivity|exact Result].
Qed.
Definition PopTrace events result:=
 (events=[CountRead 0] /\ result=None) \/
 exists value,value<>0 /\ events=CountRead value::Locked::Removed result::
   match result with None=>[Unlocked]|Some _=>[Subtracted;Unlocked]end.
Theorem pop_exact events result:Runs pop events(Return result)->PopTrace events result.
Proof.
 unfold pop;intro Run;inversion Run as[p|p event mid tail last One Rest];subst;inversion One;subst.
 destruct(value=?0)eqn:Zero.
 - apply Nat.eqb_eq in Zero;subst value;destruct(returned None _ _ Rest)as[Events Result].
   injection Result as Same;subst result;unfold PopTrace;left;rewrite Events;split;reflexivity.
 - apply Nat.eqb_neq in Zero;unfold PopTrace;right;exists value;split;[exact Zero|].
   inversion Rest as[p1|p1 event1 mid1 tail1 last1 One1 Rest1];subst;inversion One1;subst.
   inversion Rest1 as[p2|p2 event2 mid2 tail2 last2 One2 Rest2];subst;inversion One2;subst.
   destruct answer as[key|].
   + inversion Rest2 as[p3|p3 event3 mid3 tail3 last3 One3 Rest3];subst;inversion One3;subst.
     inversion Rest3 as[p4|p4 event4 mid4 tail4 last4 One4 Rest4];subst;inversion One4;subst.
     destruct(returned(Some key)_ _ Rest4)as[Events Result];injection Result as Same;subst result;rewrite Events;reflexivity.
   + inversion Rest2 as[p3|p3 event3 mid3 tail3 last3 One3 Rest3];subst;inversion One3;subst.
     destruct(returned None _ _ Rest3)as[Events Result];injection Result as Same;subst result;rewrite Events;reflexivity.
Qed.
End SourceDeferredCallerTraceShapes.
Print Assumptions SourceDeferredCallerTraceShapes.enqueue_exact.
Print Assumptions SourceDeferredCallerTraceShapes.pop_exact.
