(** Construct complete claim/handshake reference executions. Every
    abstract atomic interleaving has a finite expansion using actual get
    and swap calls; a computed schedule finishes with the exact packet
    stored and commitWait reset. Native mutex/RC refinement is separate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallWaitProtocol SourceInstallWaitSafety SourceInstallWaitRefs
 SourceInstallWaitRefinement SourceInstallRecordCalls SourceInstallRecordState SourceTypedRefProtocol SourceValueRefCalls.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallWaitExecution.
Module P:=SourceInstallWaitProtocol.
Module Q:=SourceInstallWaitRefs.
Module F:=SourceInstallWaitRefinement.
Module S:=SourceInstallRecordState.
Module R:=SourceInstallRecordCalls.
Module V:=SourceValueRefCalls.
Module T:=SourceTypedRefProtocol.
Section Payload.
Context(A:Type)(payload:A)(commitOwner installOwner recordIndex:nat).
Inductive Runs:Q.State A->list P.Side->Q.State A->Prop:=
 |refl:forall s,Runs s[]s
 |more:forall s side mid trace out,Q.tick A payload commitOwner installOwner recordIndex side s=Some mid->
   Runs mid trace out->Runs s(side::trace)out.
Theorem expand start trace finish:P.Runs start trace finish->forall before,Q.control A before=start->
 Q.Ready A payload recordIndex before->exists after,Runs before trace after /\
 Q.control A after=finish /\ Q.Ready A payload recordIndex after.
Proof.
 intro Trace;induction Trace as[start|start side mid trace finish Step Rest IH];intros before Equal Ready.
 - exists before;split;[constructor|split;assumption].
 - assert(Next:P.tick side(Q.control A before)=Some mid)by(rewrite Equal;exact Step).
   destruct(F.complete A payload commitOwner installOwner recordIndex side before mid Ready Next)
   as[next[Tick[Control Valid]]].
   destruct(IH next Control Valid)as[after[Run[Final Last]]].
   exists after;split;[eapply more;[exact Tick|exact Run]|split;assumption].
Qed.
Theorem observe before trace after:Runs before trace after->Q.Ready A payload recordIndex before->
 P.Runs(Q.control A before)trace(Q.control A after) /\ Q.Ready A payload recordIndex after.
Proof.
 intro Trace;induction Trace as[s|s side mid trace out Step Rest IH];intro Ready.
 - split;[constructor|exact Ready].
 - destruct(F.sound A payload commitOwner installOwner recordIndex side s mid Ready Step)as[Tick Valid].
   destruct(IH Valid)as[Following Last];split;[eapply P.more;[exact Tick|exact Following]|exact Last].
Qed.
Definition initial:=match R.take A installOwner(T.initial(S.Free A))with
 |Some(taken,true)=>Some(Q.mkState A P.initial taken(T.initial 0))|_=>None end.
Theorem initial_ready:exists s,initial=Some s /\ Q.control A s=P.initial /\ Q.Ready A payload recordIndex s.
Proof.
 destruct(R.take_complete A installOwner(S.Free A)(T.initial(S.Free A))(R.initial_ready A))
 as[taken[Claim Ready]];cbn[S.take fst snd]in Claim,Ready.
 unfold initial;rewrite Claim;eexists;split;[reflexivity|split;[reflexivity|split;[exact Ready|apply V.initial_ready]]].
Qed.
Theorem complete:exists start trace out,initial=Some start /\ Runs start trace out /\
 P.commit(Q.control A out)=P.Returned /\ P.installer(Q.control A out)=P.Finished /\
 R.Ready A(S.Done A payload)(Q.record A out) /\ V.Ready nat 0(Q.waiting A out).
Proof.
 destruct(initial_ready)as[start[Initial[Control Ready]]].
 destruct(SourceInstallWaitSafety.completes P.initial eq_refl)as[trace[finish[Run[Returned[Finished Done]]]]].
 destruct(expand P.initial trace finish Run start Control Ready)as[out[Expanded[Final[Record Waiting]]]].
 assert(Reset:P.announced finish=false)by(exact(SourceInstallWaitSafety.returned_is_reset finish(P.initialized trace finish Run)Returned)).
 exists start,trace,out;split;[exact Initial|split;[exact Expanded|]].
 rewrite Final;split;[exact Returned|split;[exact Finished|split]].
 - rewrite Final,Done in Record;exact Record.
 - rewrite Final,Reset in Waiting;exact Waiting.
Qed.
Theorem no_lost_wakeup start trace out:initial=Some start->Runs start trace out->
 P.installer(Q.control A out)=P.Finished->P.commit(Q.control A out)<>P.Sleeping.
Proof.
 intros Initial Run Finished;destruct initial_ready as[created[Created[Control Ready]]].
 rewrite Initial in Created;injection Created as Equal;subst created.
 destruct(observe start trace out Run Ready)as[Trace Last];rewrite Control in Trace.
 exact(SourceInstallWaitSafety.no_lost_wakeup(Q.control A out)(P.initialized trace(Q.control A out)Trace)Finished).
Qed.
End Payload.
End SourceInstallWaitExecution.
Print Assumptions SourceInstallWaitExecution.expand.
Print Assumptions SourceInstallWaitExecution.complete.
Print Assumptions SourceInstallWaitExecution.no_lost_wakeup.
