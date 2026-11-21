(** release walks the actual dependents in source order and records
    precisely those actual modifyGet replies that reached zero. The
    first/rest split is computed; deferred-tree insertion is separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceSchedulerCountArray SourceSchedulerCountCalls.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReleaseCounts.
Module C:=SourceSchedulerCountArray.
Fixpoint drop deps counts:=match deps with
 |[] =>(counts,[])
 |d::rest=>let(next,ready):=C.drop counts d in
  let(final,newly):=drop rest next in(final,if ready then d::newly else newly)end.
Fixpoint walk owner deps refs:=match deps with
 |[]=>Some(refs,[])
 |d::rest=>match C.run owner refs d with
  |None=>None|Some(next,ready)=>match walk owner rest next with
   |None=>None|Some(final,newly)=>Some(final,if ready then d::newly else newly)end end end.
Theorem complete owner deps:forall counts refs,C.Ready counts refs->exists out,
 walk owner deps refs=Some(out,snd(drop deps counts)) /\ C.Ready(fst(drop deps counts))out.
Proof.
 induction deps as[|d rest IH];intros counts refs Ready.
 - exists refs;split;[reflexivity|exact Ready].
 - destruct(C.complete owner counts refs d Ready)as[next[Run Valid]].
   destruct(IH(fst(C.drop counts d))next Valid)as[out[Rest After]].
   destruct(C.drop counts d)as[values ready]eqn:Drop;cbn[fst snd]in Run,Valid,Rest,After.
   destruct(drop rest values)as[final newly]eqn:Tail;cbn[fst snd]in Rest,After.
   exists out;split;[cbn[walk drop];rewrite Run,Rest,Drop,Tail;reflexivity|cbn[drop];rewrite Drop,Tail;exact After].
Qed.
Definition splitReady newly:option nat*list nat:=match newly with[] =>(None,[])|first::rest=>(Some first,rest)end.
Definition release owner dependents refs k:=match nth_error dependents k with
 |None=>Some(refs,(None,[]))|Some deps=>match walk owner deps refs with
  |None=>None|Some(out,newly)=>Some(out,splitReady newly)end end.
Definition released dependents counts k:=match nth_error dependents k with
 |None=>(counts,(None,[]))|Some deps=>let(out,newly):=drop deps counts in(out,splitReady newly)end.
Theorem release_complete owner dependents counts refs k:C.Ready counts refs->exists out,
 release owner dependents refs k=Some(out,snd(released dependents counts k)) /\ C.Ready(fst(released dependents counts k))out.
Proof.
 intro Ready;unfold release,released;destruct(nth_error dependents k)as[deps|].
 - destruct(complete owner deps counts refs Ready)as[out[Run Valid]].
   destruct(drop deps counts)as[values newly];cbn[fst snd]in Run,Valid;exists out;rewrite Run;split;[reflexivity|exact Valid].
 - exists refs;split;[reflexivity|exact Ready].
Qed.
End SourceSchedulerReleaseCounts.
Print Assumptions SourceSchedulerReleaseCounts.release_complete.
