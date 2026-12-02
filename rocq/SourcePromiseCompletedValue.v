(** A resolver that returns after its invocation has observed a resolved
    cell. This holds for every finite protocol interleaving, not only the
    constructive schedule used to establish resolver progress. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourcePromiseProtocol SourcePromiseReady SourcePromiseResolverProgress.
Unset Implicit Arguments.
Module SourcePromiseCompletedValue.
Module P:=SourcePromiseProtocol.
Section Payload.
Context(A:Type).
Definition finished(phase:P.Phase A):=match phase with P.Unlocking _|P.Done _=>true|_=>false end.
Definition Backed who s:=finished(P.threads A s who)=true->exists value,P.stored A s=Some value.
Lemma resolved who s value:P.stored A s=Some value->Backed who s.
Proof. intros Stored _;exists value;exact Stored. Qed.
Lemma updated who s phase:finished phase=false->Backed who(P.update A s who phase).
Proof. intro Phase;unfold Backed,P.update,P.change;cbn[P.threads];rewrite P.same,Phase;discriminate. Qed.
Lemma invoked s actor value out:P.invoke A actor value s=Some out->
 P.stored A out=P.stored A s /\ Backed actor out.
Proof.
 unfold P.invoke;destruct(P.threads A s actor);try discriminate;intro Call;injection Call as Out;subst out;
 split;[reflexivity|apply updated;reflexivity|reflexivity|apply updated;reflexivity].
Qed.
Lemma invoke_preserved who s actor value out:P.invoke A actor value s=Some out->Backed who s->Backed who out.
Proof.
 intros Call Before;destruct(Nat.eq_dec who actor)as[Same|Different].
 - subst who;exact(proj2(invoked s actor value out Call)).
 - intro Done;rewrite(SourcePromiseReady.invoke_frame A s actor value out Call who Different)in Done.
   destruct(Before Done)as[stored Stored];exists stored;rewrite(proj1(invoked s actor value out Call));exact Stored.
Qed.
Lemma tick_own s who out event:P.tick A who s=Some(out,event)->Backed who s->Backed who out.
Proof.
 intros Tick Before;unfold P.tick in Tick;destruct(P.threads A s who)as[|value|value|value|value| |]eqn:Phase;try discriminate.
 - destruct(P.stored A s)as[stored|]eqn:Stored;injection Tick as Out Event;subst out event.
   + eapply resolved;exact Stored.
   + apply updated;reflexivity.
 - destruct(P.mutex A s)as[owner|]eqn:Lock;injection Tick as Out Event;subst out event.
   + exact Before.
   + unfold Backed;cbn[P.change P.threads];rewrite P.same;discriminate.
 - destruct(P.stored A s)as[stored|]eqn:Stored;injection Tick as Out Event;subst out event.
   + eapply resolved;exact Stored.
   + apply updated;reflexivity.
 - injection Tick as Out Event;subst out event;eapply resolved;reflexivity.
 - injection Tick as Out Event;subst out event.
   destruct(Before ltac:(rewrite Phase;reflexivity))as[stored Stored];eapply resolved;exact Stored.
Qed.
Lemma tick_preserved who s actor out event:P.Good A s->P.tick A actor s=Some(out,event)->Backed who s->Backed who out.
Proof.
 intros Good Tick Before;destruct(Nat.eq_dec who actor)as[Same|Different].
 - subst who;eapply tick_own;[exact Tick|exact Before].
 - intro Done;rewrite(SourcePromiseReady.tick_frame A s actor out event Tick who Different)in Done.
   destruct(Before Done)as[stored Stored];exists stored;eapply P.tick_retains;[exact Good|exact Tick|exact Stored].
Qed.
Theorem history who s out:P.Runs A s out->P.Good A s->Backed who s->Backed who out.
Proof.
 intro Run;induction Run;intros Good Before.
 - exact Before.
 - apply IHRun;[eapply P.invoke_good;[exact Good|exact H]|eapply invoke_preserved;[exact H|exact Before]].
 - apply IHRun;[eapply P.tick_good;[exact Good|exact H]|eapply tick_preserved;[exact Good|exact H|exact Before]].
Qed.
Theorem returned who value s out:P.Good A s->SourcePromiseResolverProgress.Call A who value s out->
 exists stored,P.stored A out=Some stored.
Proof.
 intros Good[start[Invoke[Run Done]]].
 pose proof(history who start out Run(P.invoke_good A s who value start Good Invoke)(proj2(invoked s who value start Invoke)))as BackedOut.
 apply BackedOut;rewrite Done;reflexivity.
Qed.
End Payload.
End SourcePromiseCompletedValue.
Print Assumptions SourcePromiseCompletedValue.returned.
