(** A fully computed finite execution with separate source publication operations.
    Selection always advances a nonfinished worker, and the derived work
    measure bounds execution; no completed trace is supplied as input. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax CachedPoolInterleaving CachedPoolInterleavingBounds CachedPoolInterleavingMeasure.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolInterleavingDrive.
Import CachedPoolInterleaving.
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
Definition next mode fe pcs s:=match choose(workers s)with None=>None|Some w=>tick mode fe pcs w s end.
Lemma next_step mode fe pcs s out:next mode fe pcs s=Some out->exists w,tick mode fe pcs w s=Some out.
Proof. unfold next;destruct(choose(workers s))as[w|];[intro;exists w;assumption|discriminate]. Qed.
Lemma next_none mode fe pcs s:CachedPoolInterleavingBounds.Holds mode fe pcs s->next mode fe pcs s=None->finished s=true.
Proof.
 intros Bounds;unfold next;destruct(choose(workers s))as[w|]eqn:Choice.
 - destruct(selected(workers s)w Choice)as[t[At Active]].
   destruct(CachedPoolInterleavingBounds.available mode fe pcs s w t Bounds At Active)as[out Run];rewrite Run;discriminate.
 - intro;exact(none(workers s)Choice).
Qed.
Fixpoint drive mode fe pcs fuel s:=match fuel with 0=>s|S fuel=>match next mode fe pcs s with
 |None=>s|Some out=>drive mode fe pcs fuel out end end.
Theorem trace mode fe pcs fuel:forall s,Runs mode fe pcs s(drive mode fe pcs fuel s).
Proof.
 induction fuel;intro s;[constructor|cbn[drive];destruct(next mode fe pcs s)as[out|]eqn:Next;[|constructor]].
 destruct(next_step mode fe pcs s out Next)as[w Tick];eapply step;[exact Tick|apply IHfuel].
Qed.
Theorem terminated mode fe pcs fuel:forall s,CachedPoolInterleavingMeasure.measure s<=fuel->
 CachedPoolInterleavingBounds.Holds mode fe pcs s->finished(drive mode fe pcs fuel s)=true.
Proof.
 induction fuel;intros s Bound Valid;cbn[drive].
 - destruct(next mode fe pcs s)as[out|]eqn:Next.
   + destruct(next_step mode fe pcs s out Next)as[w Tick];pose proof(CachedPoolInterleavingMeasure.tick mode fe pcs s w out Tick);lia.
   + exact(next_none mode fe pcs s Valid Next).
 - destruct(next mode fe pcs s)as[out|]eqn:Next.
   + destruct(next_step mode fe pcs s out Next)as[w Tick];apply IHfuel.
     * pose proof(CachedPoolInterleavingMeasure.tick mode fe pcs s w out Tick);lia.
     * exact(CachedPoolInterleavingBounds.tick mode fe pcs s w out Valid Tick).
   + exact(next_none mode fe pcs s Valid Next).
Qed.
Definition execute mode fe pcs count:=drive mode fe pcs(CachedPoolInterleavingMeasure.measure(initial count(length pcs)))(initial count(length pcs)).
Theorem complete mode fe pcs count:Runs mode fe pcs(initial count(length pcs))(execute mode fe pcs count) /\
 finished(execute mode fe pcs count)=true.
Proof.
 split;[apply trace|apply terminated;[lia|apply CachedPoolInterleavingBounds.initial_holds]].
Qed.
End CachedPoolInterleavingDrive.
Print Assumptions CachedPoolInterleavingDrive.complete.
