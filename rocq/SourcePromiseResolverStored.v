(** Every completed invoked resolver has reached an occupied result cell.
    The claim concerns availability, not which racing resolver supplied it. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourcePromiseProtocol SourcePromiseResolverProgress.
Unset Implicit Arguments.
Module SourcePromiseResolverStored.
Module P:=SourcePromiseProtocol.
Section Payload.
Context(A:Type).
Definition Present s:=exists value,P.stored A s=Some value.
Definition Safe who s:=match P.threads A s who with
 |P.Unlocking _|P.Done _=>Present s|_=>True end.
Lemma invoked_present s actor value out:P.invoke A actor value s=Some out->Present s->Present out.
Proof.
 unfold P.invoke;destruct(P.threads A s actor);try discriminate;
 intros Call Stored;injection Call as Out;subst out;exact Stored.
Qed.
Lemma ticked_present s actor out event:P.tick A actor s=Some(out,event)->Present s->Present out.
Proof.
 intros Tick[value Stored];unfold P.tick in Tick;destruct(P.threads A s actor);try discriminate;
 rewrite ?Stored in Tick;try(destruct(P.mutex A s));
 injection Tick as Out Event;subst out event;
 unfold Present;cbn[P.update P.change P.stored];try(eexists;exact Stored);eexists;reflexivity.
Qed.
Lemma invoked_safe who s actor value out:P.invoke A actor value s=Some out->Safe who s->Safe who out.
Proof.
 intros Call Before;destruct(Nat.eq_dec who actor)as[Same|Different].
 - subst who;unfold P.invoke in Call;destruct(P.threads A s actor);try discriminate;
   injection Call as Out;subst out;unfold Safe;cbn[P.update P.change P.threads];rewrite P.same;exact I.
 - pose proof(invoked_present s actor value out Call)as Stored.
   unfold P.invoke in Call;destruct(P.threads A s actor);try discriminate;
   injection Call as Out;subst out;unfold Safe;cbn[P.update P.change P.threads];rewrite P.other by exact Different;
   unfold Safe in Before;destruct(P.threads A s who);try exact I;apply Stored;exact Before.
Qed.
Lemma ticked_frame who s actor out event:who<>actor->P.tick A actor s=Some(out,event)->
 P.threads A out who=P.threads A s who.
Proof.
 intros Different;unfold P.tick;destruct(P.threads A s actor);try discriminate;
 try(destruct(P.stored A s));try(destruct(P.mutex A s));
 intro Tick;injection Tick as Out Event;subst out event;
 cbn[P.update P.change P.threads];try reflexivity;apply P.other;exact Different.
Qed.
Lemma ticked_safe who s actor out event:P.tick A actor s=Some(out,event)->Safe who s->Safe who out.
Proof.
 intros Tick Before;destruct(Nat.eq_dec who actor)as[Same|Different].
 - subst who;unfold P.tick in Tick;destruct(P.threads A s actor)eqn:Phase;try discriminate;
   try(destruct(P.stored A s)eqn:Stored);try(destruct(P.mutex A s)eqn:Lock);
   injection Tick as Out Event;subst out event;
   unfold Safe;cbn[P.update P.change P.threads];rewrite ?P.same,?Phase;try exact I;
   try(unfold Present;cbn[P.update P.change P.stored];rewrite ?Stored;eexists;reflexivity).
   all:unfold Safe in Before;rewrite Phase in Before;unfold Present in Before;rewrite Stored in Before;destruct Before as[value Impossible];discriminate.
 - unfold Safe;rewrite(ticked_frame who s actor out event Different Tick).
   unfold Safe in Before;destruct(P.threads A s who);try exact I;
   eapply ticked_present;[exact Tick|exact Before|exact Tick|exact Before].
Qed.
Theorem history who s out:P.Runs A s out->Safe who s->Safe who out.
Proof.
 intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply invoked_safe;[exact H|exact Before]|
 apply IHRun;eapply ticked_safe;[exact H|exact Before]].
Qed.
Theorem completed who value s out:SourcePromiseResolverProgress.Call A who value s out->Present out.
Proof.
 intros[start[Invoke[Run Done]]].
 assert(Started:Safe who start).
 { unfold P.invoke in Invoke;destruct(P.threads A s who);try discriminate;
   injection Invoke as Start;subst start;unfold Safe;cbn[P.update P.change P.threads];rewrite P.same;exact I. }
 pose proof(history who start out Run Started)as Result;unfold Safe in Result;rewrite Done in Result;exact Result.
Qed.
End Payload.
End SourcePromiseResolverStored.
Print Assumptions SourcePromiseResolverStored.completed.
