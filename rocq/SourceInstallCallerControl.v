(** Actual record invocations and returns have per-caller control.
    Only the currently awaited record may be unavailable. A caller cannot
    begin another record operation until its actual reply has returned;
    arbitrary other invocations and all physical ticks preserve this rule. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationArray SourceInstallInvocationTrace
 SourceInstallForeignAvailable SourceInstallTakeProgress SourceSchedulerQueueActorRecordReady SourceTypedRefProtocol ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallCallerControl.
Definition replace(pending:nat->option nat)who value:=fun observer=>if observer=?who then value else pending observer.
Lemma same pending who value:replace pending who value who=value.
Proof. unfold replace;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma other pending who value observer:observer<>who->replace pending who value observer=pending observer.
Proof. intro Different;unfold replace;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Section Payload.
Context(V:Type).
Record State:=mkState{refs:list(SourceInstallPublicationControl.State V);pending:nat->option nat}.
Definition initial n:=mkState(SourceInstallPublicationArray.initial V n)(fun _=>None).
Definition Valid s:=forall who key cell,nth_error(refs s)key=Some cell->pending s who<>Some key->SourceInstallTakeProgress.Available V who cell.
Theorem initialized n:Valid(initial n).
Proof. intros who key cell At Available;exact(SourceSchedulerQueueActorRecordReady.initial_array V who n key cell At). Qed.
Definition ExceptReady who blocked values:=forall key cell,nth_error values key=Some cell->blocked<>Some key->SourceInstallTakeProgress.Available V who cell.
Theorem uninvoked who blocked values calls event out:SourceInstallInvocationTrace.Step V values calls event out->~In who calls->
 ExceptReady who blocked values->ExceptReady who blocked out.
Proof.
 intros Run Absent Ready;destruct Run as[values index before calls event after At One];intros key cell Lookup Different.
 destruct(Nat.eq_dec key index)as[Equal|Other].
 - subst key;rewrite(SourceInstallPublicationArray.same V values index before after At)in Lookup;injection Lookup as Equal;subst cell.
   eapply SourceInstallForeignAvailable.available;[eapply SourceInstallInvocationTrace.foreign;[exact One|exact Absent]|apply(Ready index before);assumption].
 - rewrite SourceInstallPublicationArray.other in Lookup by exact Other;apply(Ready key cell);assumption.
Qed.
Inductive Step:State->State->Prop:=
 |invoke:forall s owner key event out,pending s owner=None->SourceInstallInvocationTrace.Step V(refs s)[owner](key,event)out->
   Step s(mkState out(replace(pending s)owner(Some key)))
 |tick:forall s key event out,SourceInstallInvocationTrace.Step V(refs s)[](key,event)out->Step s(mkState out(pending s))
 |returned:forall s owner key cell reply,pending s owner=Some key->nth_error(refs s)key=Some cell->
   SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference V cell)owner=SourceTypedRefProtocol.Returned reply->
   Step s(mkState(refs s)(replace(pending s)owner None)).
Theorem invoked s owner key event out:Valid s->pending s owner=None->SourceInstallInvocationTrace.Step V(refs s)[owner](key,event)out->
 Valid(mkState out(replace(pending s)owner(Some key))).
Proof.
 intros Before Free Actual;intros observer index cell At Unblocked;cbn[refs pending]in At,Unblocked.
 destruct(Nat.eq_dec observer owner)as[Equal|Different].
 - subst observer;rewrite same in Unblocked.
   assert(NotKey:index<>key)by(intro Equal;subst index;contradiction).
   inversion Actual as[values selected old calls ev next Lookup One];subst.
   rewrite SourceInstallPublicationArray.other in At by exact NotKey.
   apply(Before owner index cell At);rewrite Free;discriminate.
 - rewrite other in Unblocked by exact Different.
   eapply uninvoked;[exact Actual|cbn;intros[Equal|Impossible];[congruence|contradiction]|exact(Before observer)|exact At|exact Unblocked].
Qed.
Theorem one s out:Step s out->Valid s->Valid out.
Proof.
 intro Run;destruct Run as[s owner key event out Free Actual|s key event out Actual|s owner key cell reply Pending At Reply];intro Before.
 - eapply invoked;eassumption.
 - intros observer index cell Lookup Unblocked;eapply uninvoked;[exact Actual|cbn;tauto|exact(Before observer)|exact Lookup|exact Unblocked].
 - intros observer index value Lookup Unblocked;cbn[refs pending]in Lookup,Unblocked.
   destruct(Nat.eq_dec observer owner)as[Equal|Different].
   + subst observer;destruct(Nat.eq_dec index key)as[Equal|NotKey].
     * subst index;rewrite At in Lookup;injection Lookup as Equal;subst value;right;exists reply;exact Reply.
     * apply(Before owner index value Lookup);rewrite Pending;intro Equal;injection Equal as Equal;congruence.
   + apply(Before observer index value Lookup);rewrite<-other with(who:=owner)(value:=None)by exact Different;exact Unblocked.
Qed.
Inductive Runs:State->State->Prop:=
 |done:forall s,Runs s s
 |more:forall s mid out,Step s mid->Runs mid out->Runs s out.
Theorem history s out:Runs s out->Valid s->Valid out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;eassumption]. Qed.
Theorem available n out who:Runs(initial n)out->pending out who=None->SourceSchedulerQueueActorRecordReady.ArrayReady V who(refs out).
Proof.
 intros Run Free;pose proof(history(initial n)out Run(initialized n))as Good.
 intros key cell At;apply(Good who key cell At);rewrite Free;discriminate.
Qed.
End Payload.
End SourceInstallCallerControl.
Print Assumptions SourceInstallCallerControl.available.
