(** Source state-array lookup around the actual tryTake, done store and
    peek calls, including their no-op/false missing-record branches. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceInstallRecordState SourceInstallRecordCalls
 SourceTypedRefProtocol ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallRecordArray.
Module S:=SourceInstallRecordState.
Module C:=SourceInstallRecordCalls.
Module P:=SourceTypedRefProtocol.
Module A:=ExportRoundsSet.
Section Payload.
Context(V:Type).
Definition Value:=S.RecordState V.
Definition Ref:=P.State Value bool.
Definition Ready:=Forall2(C.Ready V).
Definition initial n:list Ref:=repeat(P.initial(S.Free V))n.
Definition take owner refs k:=match nth_error refs k with
 |None=>Some(refs,false)|Some ref=>match C.take V owner ref with
   |None=>None|Some(out,answer)=>Some(A.set Ref refs k out,answer)end end.
Definition store owner refs k q:=match nth_error refs k with
 |None=>Some refs|Some ref=>match C.store V owner q ref with
   |None=>None|Some out=>Some(A.set Ref refs k out)end end.
Definition peek owner refs k:=match nth_error refs k with
 |None=>Some(refs,None)|Some ref=>match C.peek V owner ref with
   |None=>None|Some(out,answer)=>Some(A.set Ref refs k out,answer)end end.
Theorem initial_ready n:Ready(repeat(S.Free V)n)(initial n).
Proof. induction n;cbn[initial repeat];constructor;[apply C.initial_ready|exact IHn]. Qed.
Lemma lookup values refs:Ready values refs->forall k,
 match nth_error values k,nth_error refs k with
 |Some value,Some ref=>C.Ready V value ref|None,None=>True|_,_=>False end.
Proof.
 intro All;induction All;intro k;[rewrite !nth_error_nil;exact I|].
 destruct k;cbn[nth_error];[exact H|apply IHAll].
Qed.
Lemma updated values refs k value ref:Ready values refs->C.Ready V value ref->
 Ready(A.set Value values k value)(A.set Ref refs k ref).
Proof.
 intros All Good;revert k;induction All;intro k;[constructor|].
 destruct k;cbn[A.set];constructor;assumption||apply IHAll.
Qed.
Lemma set_same(T:Type)(xs:list T):forall k value,nth_error xs k=Some value->A.set T xs k value=xs.
Proof.
 induction xs as[|x rest IH];intros[|k]value Found;try discriminate.
 - cbn[nth_error]in Found;injection Found as Equal;subst value;reflexivity.
 - cbn[A.set];f_equal;apply IH;exact Found.
Qed.
Lemma set_missing(T:Type)(xs:list T):forall k value,nth_error xs k=None->A.set T xs k value=xs.
Proof.
 induction xs as[|x rest IH];intros[|k]value Found;try reflexivity;try discriminate.
 cbn[A.set];f_equal;apply IH;exact Found.
Qed.
Theorem take_complete owner values refs k:Ready values refs->exists out,
 take owner refs k=Some(out,fst(S.tryTake V values k)) /\ Ready(snd(S.tryTake V values k))out.
Proof.
 intro All;pose proof(lookup values refs All k)as At;unfold take,S.tryTake.
 destruct(nth_error values k)as[value|]eqn:ValueAt;destruct(nth_error refs k)as[ref|]eqn:RefAt;try contradiction.
 - destruct(C.take_complete V owner value ref At)as[next[Call Good]];rewrite Call.
   destruct(S.take V value)as[answer nextValue];cbn[fst snd]in Call,Good|-*.
   exists(A.set Ref refs k next);split;[reflexivity|apply updated;assumption].
 - exists refs;split;[reflexivity|exact All].
Qed.
Theorem store_complete owner values refs k q:Ready values refs->exists out,
 store owner refs k q=Some out /\ Ready(S.publish V values k q)out.
Proof.
 intro All;pose proof(lookup values refs All k)as At;unfold store,S.publish.
 destruct(nth_error values k)as[value|]eqn:ValueAt;destruct(nth_error refs k)as[ref|]eqn:RefAt;try contradiction.
 - destruct(C.store_complete V owner q value ref At)as[next[Call Good]];rewrite Call.
   exists(A.set Ref refs k next);split;[reflexivity|apply updated;assumption].
 - exists refs;split;[reflexivity|change(Ready(A.set Value values k(S.Done V q))refs);rewrite(set_missing Value values k(S.Done V q)ValueAt);exact All].
Qed.
Theorem peek_complete owner values refs k:Ready values refs->exists out,
 peek owner refs k=Some(out,S.peekDone V values k) /\ Ready values out.
Proof.
 intro All;pose proof(lookup values refs All k)as At;unfold peek,S.peekDone.
 destruct(nth_error values k)as[value|]eqn:ValueAt;destruct(nth_error refs k)as[ref|]eqn:RefAt;try contradiction.
 - destruct(C.peek_complete V owner value ref At)as[next[Call Good]];rewrite Call.
   exists(A.set Ref refs k next);split;[reflexivity|].
   pose proof(updated values refs k value next All Good)as Valid;rewrite(set_same Value values k value ValueAt)in Valid;exact Valid.
 - exists refs;split;[reflexivity|exact All].
Qed.
End Payload.
End SourceInstallRecordArray.
Print Assumptions SourceInstallRecordArray.take_complete.
Print Assumptions SourceInstallRecordArray.store_complete.
