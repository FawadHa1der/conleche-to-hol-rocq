(** A fully computed finite execution of the atomic-step pool projection.
    Selection always advances a nonfinished worker, and the derived work
    measure bounds execution; no completed trace is supplied as input. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax CachedPoolSchedule CachedPoolScheduleBounds CachedPoolScheduleMeasure.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolScheduleDrive.
Import CachedPoolSchedule.
Fixpoint choose ts:=match ts with []=>None|t::rest=>if done t then option_map S(choose rest)else Some 0 end.
Lemma selected ts:forall w,choose ts=Some w->exists t,nth_error ts w=Some t /\ done t=false.
Proof.
 induction ts as[|t ts IH];intros w Found;[discriminate|].
 cbn[choose]in Found;destruct(done t)eqn:Finished.
 - destruct(choose ts)as[k|]eqn:Tail;[|discriminate];inversion Found;subst w.
   destruct(IH k eq_refl)as[u[At NotDone]];exists u;split;[exact At|exact NotDone].
 - inversion Found;subst w;exists t;split;[reflexivity|exact Finished].
Qed.
Lemma none ts:choose ts=None->forallb done ts=true.
Proof.
 induction ts as[|t ts IH];[reflexivity|].
 cbn[choose forallb];destruct(done t)eqn:Finished;[|discriminate].
 destruct(choose ts);[discriminate|intro;cbn;apply IH;reflexivity].
Qed.
Theorem available mode fe pcs s w t:CachedPoolScheduleBounds.Holds(length pcs)s->
 nth_error(workers s)w=Some t->done t=false->exists out,tick mode fe pcs w s=Some out.
Proof.
 intros Bounds At Active.
 assert(Good:CachedPoolScheduleBounds.Good(length pcs)(cursor s)t).
 {apply Forall_forall with(x:=t)in Bounds;[exact Bounds|eapply nth_error_In;exact At]. }
 unfold tick;rewrite At;destruct t as[fuel stage history result];cbn[phase remaining claims rows]in *.
 unfold done in Active;cbn[phase]in Active.
 destruct stage as[|k|k observed|];[destruct fuel as[|fuel]| | |discriminate].
 - eexists;reflexivity.
 - destruct(nth_error pcs(cursor s));eexists;reflexivity.
 - eexists;reflexivity.
 - destruct Good as[_[_ Valid]];cbn[CachedPoolScheduleBounds.Valid phase]in Valid.
   destruct(nth_error pcs k)as[pc|]eqn:Record;[eexists;reflexivity|apply nth_error_None in Record;lia].
Qed.
Definition next mode fe pcs s:=match choose(workers s)with None=>None|Some w=>tick mode fe pcs w s end.
Lemma next_step mode fe pcs s out:next mode fe pcs s=Some out->exists w,tick mode fe pcs w s=Some out.
Proof. unfold next;destruct(choose(workers s))as[w|];[intro;exists w;assumption|discriminate]. Qed.
Lemma next_none mode fe pcs s:CachedPoolScheduleBounds.Holds(length pcs)s->next mode fe pcs s=None->finished s=true.
Proof.
 intros Bounds;unfold next;destruct(choose(workers s))as[w|]eqn:Choice.
 - destruct(selected(workers s)w Choice)as[t[At Active]].
   destruct(available mode fe pcs s w t Bounds At Active)as[out Run];rewrite Run;discriminate.
 - intro;exact(none(workers s)Choice).
Qed.
Fixpoint drive mode fe pcs fuel s:=match fuel with 0=>s|S fuel=>match next mode fe pcs s with
 |None=>s|Some out=>drive mode fe pcs fuel out end end.
Theorem trace mode fe pcs fuel:forall s,Runs mode fe pcs s(drive mode fe pcs fuel s).
Proof.
 induction fuel;intro s;[constructor|cbn[drive];destruct(next mode fe pcs s)as[out|]eqn:Next;[|constructor]].
 destruct(next_step mode fe pcs s out Next)as[w Tick];eapply step;[exact Tick|apply IHfuel].
Qed.
Theorem terminated mode fe pcs fuel:forall s,CachedPoolScheduleMeasure.measure s<=fuel->
 CachedPoolScheduleBounds.Holds(length pcs)s->finished(drive mode fe pcs fuel s)=true.
Proof.
 induction fuel;intros s Bound Valid;cbn[drive].
 - destruct(next mode fe pcs s)as[out|]eqn:Next.
   + destruct(next_step mode fe pcs s out Next)as[w Tick];pose proof(CachedPoolScheduleMeasure.tick mode fe pcs s w out Tick);lia.
   + exact(next_none mode fe pcs s Valid Next).
 - destruct(next mode fe pcs s)as[out|]eqn:Next.
   + destruct(next_step mode fe pcs s out Next)as[w Tick];apply IHfuel.
     * pose proof(CachedPoolScheduleMeasure.tick mode fe pcs s w out Tick);lia.
     * exact(CachedPoolScheduleBounds.tick mode fe pcs s w out Valid Tick).
   + exact(next_none mode fe pcs s Valid Next).
Qed.
Definition execute mode fe pcs count:=drive mode fe pcs(CachedPoolScheduleMeasure.measure(initial count(length pcs)))(initial count(length pcs)).
Theorem complete mode fe pcs count:Runs mode fe pcs(initial count(length pcs))(execute mode fe pcs count) /\
 finished(execute mode fe pcs count)=true.
Proof.
 split;[apply trace|apply terminated;[lia|apply CachedPoolScheduleBounds.initial_holds]].
Qed.
End CachedPoolScheduleDrive.
Print Assumptions CachedPoolScheduleDrive.complete.
