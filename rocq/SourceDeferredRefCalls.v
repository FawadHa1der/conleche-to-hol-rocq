(** Source deferred tree/counter operations execute the typed get and
    modifyGet protocols in their actual source order. Mutex ownership is
    a separate outer protocol; these are its critical-section calls. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceTreeCore SourceDeferredTreeValues SourceDeferredTreeBatch
 SourceTypedRefProtocol SourceTypedRefCalls.
Import SourceTreeCore.
Unset Implicit Arguments.
Module SourceDeferredRefCalls.
Module P:=SourceTypedRefProtocol.
Module C:=SourceTypedRefCalls.
Module V:=SourceDeferredTreeValues.
Module B:=SourceDeferredTreeBatch.
Definition Reply:Type:=unit+option nat.
Record State:=mkState{tree:C.Ref Tree Reply;count:C.Ref nat unit}.
Definition Ready t n s:=C.Ready Tree Reply t(tree s) /\ C.Ready nat unit n(count s).
Definition initial:=mkState(P.initial Leaf)(P.initial 0).
Definition enqueue owner records s:=match C.modify Tree Reply owner(fun t=>(inl tt,B.run records t))(tree s)with
 |Some(next,inl _)=>match C.modify nat unit owner(fun n=>(tt,n+length records))(count s)with
   |Some(counter,_)=>Some(mkState next counter)|None=>None end
 |_=>None end.
Definition popTree t:Reply*Tree:=(inr(fst(V.pop t)),snd(V.pop t)).
Definition pop owner s:=match C.get nat unit owner(count s)with
 |None=>None|Some(counter,n)=>if n=?0 then Some(mkState(tree s)counter,None)
   else match C.modify Tree Reply owner popTree(tree s)with
   |Some(next,inr reply)=>match reply with
     |None=>Some(mkState next counter,None)
     |Some key=>match C.modify nat unit owner(fun c=>(tt,c-1))counter with
       |Some(last,_)=>Some(mkState next last,Some key)|None=>None end end
   |_=>None end end.
Definition popped t n:=if n=?0 then(None,(t,n))else
 let(reply,next):=V.pop t in(reply,(next,match reply with None=>n|Some _=>n-1 end)).
Theorem initialized:Ready Leaf 0 initial.
Proof. split;apply C.initial. Qed.
Theorem enqueue_complete owner records t n s:Ready t n s->exists out,
 enqueue owner records s=Some out /\ Ready(B.run records t)(n+length records)out.
Proof.
 intros[TreeReady Count];destruct(C.modify_complete Tree Reply owner(fun t=>(inl tt,B.run records t))t(tree s)TreeReady)
 as[next[Call Good]];cbn[fst snd]in Call,Good.
 destruct(C.modify_complete nat unit owner(fun n=>(tt,n+length records))n(count s)Count)as[counter[CountCall CountGood]];cbn[fst snd]in CountCall,CountGood.
 exists(mkState next counter);split;[unfold enqueue;rewrite Call,CountCall;reflexivity|split;assumption].
Qed.
Theorem pop_complete owner t n s:Ready t n s->exists out,
 pop owner s=Some(out,fst(popped t n)) /\ Ready(fst(snd(popped t n)))(snd(snd(popped t n)))out.
Proof.
 intros[TreeReady Count];destruct(C.get_complete nat unit owner n(count s)Count)as[counter[Get CountGood]].
 unfold pop,popped;rewrite Get;destruct(n=?0)eqn:Zero.
 - exists(mkState(tree s)counter);split;[reflexivity|split;assumption].
 - destruct(C.modify_complete Tree Reply owner popTree t(tree s)TreeReady)as[next[Call Good]].
   unfold popTree in Call,Good;destruct(V.pop t)as[reply value]eqn:Value;cbn[fst snd]in Call,Good;fold popTree in Call;rewrite Call.
   destruct reply as[key|].
   + destruct(C.modify_complete nat unit owner(fun c=>(tt,c-1))n counter CountGood)as[last[CountCall LastGood]];cbn[fst snd]in CountCall,LastGood.
     rewrite CountCall;exists(mkState next last);split;[reflexivity|split;assumption].
   + exists(mkState next counter);split;[reflexivity|split;assumption].
Qed.
End SourceDeferredRefCalls.
Print Assumptions SourceDeferredRefCalls.enqueue_complete.
Print Assumptions SourceDeferredRefCalls.pop_complete.
