(** A source caller waits on its own invocation while other callers run.
    Actual get/modify phases preserve the result type, and other callers
    cannot replace its pending callback or completed reply. *)
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames.
Unset Implicit Arguments.
Module SourceTypedRefAwait.
Import SourceTypedRefProtocol.
Section Values.
Context(V R:Type).
Inductive Call:=Get|Modify(f:V->R*V).
Definition request(call:Call):SourceTypedRefHistory.Request V R:=match call with
 |Get=>SourceTypedRefHistory.Get|Modify f=>SourceTypedRefHistory.ModifyGet f end.
Definition Fits(call:Call)(phase:Phase V R):Prop:=match call with
 |Get=>match phase with WaitingGet|HeldGet _ _|Returned(inl _)=>True|_=>False end
 |Modify f=>match phase with WaitingModify g|HeldModify g _=>g=f|Returned(inr _)=>True|_=>False end end.
Theorem invoked call s who out:SourceTypedRefHistory.invoke V R who(request call)s=Some out->Fits call(threads out who).
Proof.
 intro Run;rewrite(SourceTypedRefThreadFrames.invoke_owner V R s who(request call)out Run);destruct call;exact I||reflexivity.
Qed.
Theorem ticked call s who out event:Fits call(threads s who)->tick who s=Some(out,event)->Fits call(threads out who).
Proof.
 intros Fit Run;unfold tick in Run;destruct(threads s who)as[| |f|value copied|f value|reply|next]eqn:Phase;try discriminate.
 - destruct(cell s);injection Run as Out Event;subst out event;[cbn[threads];rewrite same|rewrite Phase];destruct call;exact Fit.
 - destruct(cell s);injection Run as Out Event;subst out event;[cbn[threads];rewrite same|rewrite Phase];destruct call;exact Fit.
 - destruct copied;injection Run as Out Event;subst out event;unfold update;cbn[threads];rewrite same;destruct call;exact Fit.
 - injection Run as Out Event;subst out event;cbn[threads];rewrite same;destruct call;contradiction||exact I.
 - destruct call;contradiction.
Qed.
Theorem invoked_other call s owner op out who:who<>owner->Fits call(threads s who)->
 SourceTypedRefHistory.invoke V R owner op s=Some out->Fits call(threads out who).
Proof.
 intros Different Fit Run;rewrite(SourceTypedRefThreadFrames.invoke_other V R s owner op out Run who Different);exact Fit.
Qed.
Theorem ticked_other call s owner out event who:who<>owner->Fits call(threads s who)->
 tick owner s=Some(out,event)->Fits call(threads out who).
Proof.
 intros Different Fit Run;rewrite(SourceTypedRefThreadFrames.tick_other V R s owner out event Run who Different);exact Fit.
Qed.
Inductive Step(call:Call)(who:nat):State V R->State V R->Prop:=
 |advance:forall s out event,tick who s=Some(out,event)->Step call who s out
 |other_call:forall s owner op out,who<>owner->SourceTypedRefHistory.invoke V R owner op s=Some out->Step call who s out
 |other_tick:forall s owner out event,who<>owner->tick owner s=Some(out,event)->Step call who s out.
Theorem one call who s out:Step call who s out->Fits call(threads s who)->Fits call(threads out who).
Proof.
 intro Run;destruct Run;intro Fit.
 - eapply ticked;[exact Fit|exact H].
 - eapply invoked_other;[exact H|exact Fit|exact H0].
 - eapply ticked_other;[exact H|exact Fit|exact H0].
Qed.
Theorem get_reply s who reply:Fits Get(threads s who)->threads s who=Returned reply->exists value,reply=inl value.
Proof. intros Fit Reply;rewrite Reply in Fit;destruct reply;[eexists;reflexivity|contradiction]. Qed.
Theorem modify_reply f s who reply:Fits(Modify f)(threads s who)->threads s who=Returned reply->exists answer,reply=inr answer.
Proof. intros Fit Reply;rewrite Reply in Fit;destruct reply;[contradiction|eexists;reflexivity]. Qed.
Inductive Runs(call:Call)(who:nat):State V R->State V R->Prop:=
 |done:forall s,Runs call who s s
 |more:forall s mid out,Step call who s mid->Runs call who mid out->Runs call who s out.
Theorem preserved call who s out:Runs call who s out->Fits call(threads s who)->Fits call(threads out who).
Proof. intro Run;induction Run;intro Fit;[exact Fit|apply IHRun;eapply one;[exact H|exact Fit]]. Qed.
Theorem returned_step call who s out reply:Step call who s out->threads s who=Returned reply->threads out who=Returned reply.
Proof.
 intro Run;destruct Run as[s out event Tick|s caller op out Different Invoke|s caller out event Different Tick];intro Reply.
 - rewrite(SourceTypedRefThreadFrames.returned V R s who reply Reply)in Tick;discriminate.
 - rewrite(SourceTypedRefThreadFrames.invoke_other V R s caller op out Invoke who Different);exact Reply.
 - rewrite(SourceTypedRefThreadFrames.tick_other V R s caller out event Tick who Different);exact Reply.
Qed.
Theorem returned_history call who s out reply:Runs call who s out->threads s who=Returned reply->threads out who=Returned reply.
Proof. intro Run;induction Run;intro Reply;[exact Reply|apply IHRun;eapply returned_step;[exact H|exact Reply]]. Qed.
Theorem read_event(s:State V R)caller out who value:tick caller s=Some(out,Read who value)->
 who=caller /\ threads out caller=Returned(inl value).
Proof.
 unfold tick;destruct(threads s caller)as[| |f|held copied|f held|reply|next];try discriminate;
 try(destruct(cell s);discriminate).
 destruct copied;[|discriminate];intro Run;injection Run as Out Who Value;subst out who value;
 split;[reflexivity|cbn[threads];apply same].
Qed.
End Values.
End SourceTypedRefAwait.
Print Assumptions SourceTypedRefAwait.one.
Print Assumptions SourceTypedRefAwait.get_reply.
Print Assumptions SourceTypedRefAwait.returned_history.
