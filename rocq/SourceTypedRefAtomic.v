(** Computed finite get, modifyGet and swap calls on an occupied source
    reference. Reply types, final cell values and all other thread slots
    are preserved explicitly, for constructing install/commit executions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefAtomic.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Section Values.
Context(V R:Type).
Definition response(event:P.Event V R):option(V+R):=match event with
 |P.Silent=>None|P.Read _ value|P.Swapped _ value _=>Some(inl value)
 |P.Modify _ _ value _=>Some(inr value)end.
Definition answer(op:H.Request V R)(value:V):(V+R)*V:=match op with
 |H.Get=>(inl value,value)|H.ModifyGet f=>(inr(fst(f value)),snd(f value))|H.Swap next=>(inl value,next)end.
Fixpoint drive fuel w(s:P.State V R):option(P.State V R*(V+R)):=match fuel with
 |0=>None|S fuel=>match P.tick w s with None=>None|Some(out,event)=>
  match response event with Some result=>Some(out,result)|None=>drive fuel w out end end end.
Definition run w op s:=match H.invoke V R w op s with None=>None|Some start=>drive 3 w start end.
Definition Quiet(p:P.Phase V R):=p=P.Idle \/ exists value,p=P.Returned value.
Definition AllQuiet(s:P.State V R):=forall w,Quiet(P.threads s w).
Theorem drive_history fuel w:forall s out result,drive fuel w s=Some(out,result)->
 exists events,H.Runs V R s events out.
Proof.
 induction fuel;intros s out result Run;[discriminate|].
 cbn[drive]in Run;destruct(P.tick w s)as[[mid event]|]eqn:Tick;[|discriminate].
 destruct(response event)as[reply|].
 - inversion Run;subst mid result;exists[event];eapply H.more;[eapply H.advance;exact Tick|constructor].
 - destruct(IHfuel mid out result Run)as[events Trace];exists(event::events);eapply H.more;[eapply H.advance;exact Tick|exact Trace].
Qed.
Theorem history w op s out result:run w op s=Some(out,result)->exists events,H.Runs V R s events out.
Proof.
 unfold run;destruct(H.invoke V R w op s)as[start|]eqn:Call;[|discriminate].
 intro Run;destruct(drive_history 3 w start out result Run)as[events Trace].
 exists(P.Silent::events);eapply H.more;[eapply H.call;exact Call|exact Trace].
Qed.
Theorem completes w op s value:P.cell s=Some value->Quiet(P.threads s w)->exists out result,
 run w op s=Some(out,result) /\ result=fst(answer op value) /\
 P.cell out=Some(snd(answer op value)) /\ P.threads out w=P.Returned result /\
 (forall j,j<>w->P.threads out j=P.threads s j).
Proof.
 destruct s as[cell threads];cbn[P.cell P.threads];intros Cell Phase;subst cell.
 destruct Phase as[Idle|[old Returned]];destruct op;unfold run,H.invoke;cbn[P.threads];
 try rewrite Idle;try rewrite Returned.
 all:repeat first[progress cbv[H.waiting drive P.tick P.update P.cell P.threads P.replace response answer]|rewrite Nat.eqb_refl].
 all:eexists;eexists;split;[reflexivity|].
 all:repeat split;try(rewrite ?Nat.eqb_refl;reflexivity).
 all:intros j Different;apply Nat.eqb_neq in Different;rewrite ?Different;reflexivity.
Qed.
Theorem complete_good w op s value:P.Good value s->P.cell s=Some value->AllQuiet s->exists out result events,
 run w op s=Some(out,result) /\ H.Runs V R s events out /\ result=fst(answer op value) /\
 P.Good(snd(answer op value))out /\ P.cell out=Some(snd(answer op value)) /\ AllQuiet out.
Proof.
 intros Valid Cell All;destruct(completes w op s value Cell(All w))as[out[result[Run[Reply[Stored[Returned Frame]]]]]].
 destruct(history w op s out result Run)as[events Trace].
 destruct(H.trace V R value s events out Trace Valid)as[next[Seen GoodOut]].
 assert(Equal:snd(answer op value)=next)by(unfold P.Good in GoodOut;rewrite Stored in GoodOut;exact(proj1 GoodOut)).
 rewrite<-Equal in GoodOut.
 exists out,result,events;split;[exact Run|split;[exact Trace|split;[exact Reply|split;[exact GoodOut|split;[exact Stored|]]]]].
 intro j;destruct(Nat.eq_dec j w)as[->|Different].
 - right;exists result;exact Returned.
 - rewrite Frame by exact Different;apply All.
Qed.
End Values.
End SourceTypedRefAtomic.
Print Assumptions SourceTypedRefAtomic.complete_good.
