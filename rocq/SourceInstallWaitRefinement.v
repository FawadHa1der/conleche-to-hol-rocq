(** Expand each handshake read/store into computed reference calls.
    Mutex transitions retain their explicit value-control contract. *)
From ConLeche Require Import SourceInstallWaitProtocol SourceInstallWaitRefs.
Unset Implicit Arguments.
Module SourceInstallWaitRefinement.
Module P:=SourceInstallWaitProtocol.
Module Q:=SourceInstallWaitRefs.
Section Payload.
Context(A:Type)(payload:A)(commitOwner installOwner recordIndex:nat).
Lemma keep_ready s next:Q.Ready A payload recordIndex s->P.done next=P.done(Q.control A s)->
 P.announced next=P.announced(Q.control A s)->Q.Ready A payload recordIndex(Q.keep A s next).
Proof.
 intros Ready Done Announced;unfold Q.Ready,Q.keep;cbn[Q.control Q.record Q.waiting];rewrite Done,Announced;exact Ready.
Qed.
Lemma local_definition side s:P.localStep side(Q.control A s)=true->
 Q.tick A payload commitOwner installOwner recordIndex side s=option_map(Q.keep A s)(P.tick side(Q.control A s)).
Proof.
 destruct side;unfold P.localStep,Q.tick.
 - destruct(P.commit(Q.control A s));intro Local;try discriminate;reflexivity.
 - destruct(P.installer(Q.control A s));intro Local;try discriminate;reflexivity.
 - intro;reflexivity.
Qed.
Lemma local_complete side s out:Q.Ready A payload recordIndex s->P.localStep side(Q.control A s)=true->
 P.tick side(Q.control A s)=Some out->exists next,Q.tick A payload commitOwner installOwner recordIndex side s=Some next /\
 Q.control A next=out /\ Q.Ready A payload recordIndex next.
Proof.
 intros Ready Local Step;exists(Q.keep A s out);split.
 - rewrite(local_definition side s Local),Step;reflexivity.
 - split;[reflexivity|destruct(P.local_fields side(Q.control A s)out Local Step)as[Done Announced];apply keep_ready;assumption].
Qed.
Theorem complete side s out:Q.Ready A payload recordIndex s->P.tick side(Q.control A s)=Some out->
 exists next,Q.tick A payload commitOwner installOwner recordIndex side s=Some next /\
 Q.control A next=out /\ Q.Ready A payload recordIndex next.
Proof.
 intros Ready Step;destruct side.
 - destruct(P.commit(Q.control A s))eqn:Phase.
   all:try(solve[eapply local_complete;[exact Ready|unfold P.localStep;rewrite Phase;reflexivity|exact Step]]).
   + destruct(Q.read_record A payload commitOwner recordIndex s false Ready)as[next[Read[Control Valid]]].
     exists next;split;[unfold Q.tick;rewrite Phase;exact Read|split;[|exact Valid]].
     unfold P.tick in Step;rewrite Phase in Step;injection Step as Equal;rewrite Control;exact Equal.
   + destruct(Q.announced A payload commitOwner recordIndex s true P.Acquire Ready)as[next[Write[Control Valid]]].
     exists next;split;[unfold Q.tick;rewrite Phase;exact Write|split;[|exact Valid]].
     unfold P.tick in Step;rewrite Phase in Step;injection Step as Equal;rewrite Control;exact Equal.
   + destruct(Q.read_record A payload commitOwner recordIndex s true Ready)as[next[Read[Control Valid]]].
     exists next;split;[unfold Q.tick;rewrite Phase;exact Read|split;[|exact Valid]].
     unfold P.tick in Step;rewrite Phase in Step;injection Step as Equal;rewrite Control;exact Equal.
   + destruct(Q.announced A payload commitOwner recordIndex s false P.Returned Ready)as[next[Write[Control Valid]]].
     exists next;split;[unfold Q.tick;rewrite Phase;exact Write|split;[|exact Valid]].
     unfold P.tick in Step;rewrite Phase in Step;injection Step as Equal;rewrite Control;exact Equal.
 - destruct(P.installer(Q.control A s))eqn:Phase.
   all:try(solve[eapply local_complete;[exact Ready|unfold P.localStep;rewrite Phase;reflexivity|exact Step]]).
   + destruct(Q.published A payload installOwner recordIndex s Ready)as[next[Write[Control Valid]]].
     exists next;split;[unfold Q.tick;rewrite Phase;exact Write|split;[|exact Valid]].
     unfold P.tick in Step;rewrite Phase in Step;injection Step as Equal;rewrite Control;exact Equal.
   + destruct(Q.read_waiting A payload installOwner recordIndex s Ready)as[next[Read[Control Valid]]].
     exists next;split;[unfold Q.tick;rewrite Phase;exact Read|split;[|exact Valid]].
     unfold P.tick in Step;rewrite Phase in Step;injection Step as Equal;rewrite Control;exact Equal.
 - eapply local_complete;[exact Ready|reflexivity|exact Step].
Qed.
Lemma blocked_local side s:P.tick side(Q.control A s)=None->P.localStep side(Q.control A s)=true.
Proof.
 destruct side;unfold P.tick,P.localStep.
 - destruct(P.commit(Q.control A s));intro Blocked;try discriminate;reflexivity.
 - destruct(P.installer(Q.control A s));intro Blocked;try discriminate;reflexivity.
 - intro;reflexivity.
Qed.
Theorem sound side s out:Q.Ready A payload recordIndex s->
 Q.tick A payload commitOwner installOwner recordIndex side s=Some out->
 P.tick side(Q.control A s)=Some(Q.control A out) /\ Q.Ready A payload recordIndex out.
Proof.
 intros Ready Run;destruct(P.tick side(Q.control A s))as[next|]eqn:Step.
 - destruct(complete side s next Ready Step)as[actual[Computed[Control Valid]]].
   rewrite Run in Computed;injection Computed as Equal;subst actual;rewrite Control;split;[reflexivity|exact Valid].
 - rewrite(local_definition side s(blocked_local side s Step)),Step in Run;discriminate.
Qed.
End Payload.
End SourceInstallWaitRefinement.
Print Assumptions SourceInstallWaitRefinement.complete.
Print Assumptions SourceInstallWaitRefinement.sound.
