(** Finite computation of a schedule whose reference calls execute their
    concrete bounded take/duplicate/put protocols. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import CachedPoolReferences CachedPoolReferenceSettled CachedPoolReferenceMacro
 CachedPoolReferenceMacroCorrect CachedPoolReferenceMacroAvailable CachedPoolReferenceCollected
 CachedPoolInterleaving CachedPoolInterleavingDrive CachedPoolInterleavingBounds CachedPoolInterleavingMeasure.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolReferenceDrive.
Import CachedPoolReferences.
Module M:=CachedPoolReferenceMacro.
Module S:=CachedPoolReferenceSettled.
Module D:=CachedPoolInterleavingDrive.
Module B:=CachedPoolInterleavingBounds.
Definition Holds mode fe pcs s:=S.Settled s /\ B.Holds mode fe pcs(project s).
Lemma initial_holds mode fe pcs count:Holds mode fe pcs(initial count(length pcs)).
Proof. split;[apply S.initial|rewrite project_initial;apply B.initial_holds]. Qed.
Lemma preserves mode fe pcs s w out:Holds mode fe pcs s->M.tick mode fe pcs w s=Some out->Holds mode fe pcs out.
Proof.
 intros[Settled Bounds]Run;destruct(CachedPoolReferenceMacroCorrect.tick mode fe pcs s w out Settled Run)as[Quiet Fine].
 split;[exact Quiet|eapply B.tick;[exact Bounds|exact Fine]].
Qed.
Definition next mode fe pcs s:=match D.choose(P.workers(project s))with
 |None=>None|Some w=>M.tick mode fe pcs w s end.
Lemma next_step mode fe pcs s out:next mode fe pcs s=Some out->exists w,M.tick mode fe pcs w s=Some out.
Proof. unfold next;destruct(D.choose(P.workers(project s)))as[w|];[intro;exists w;assumption|discriminate]. Qed.
Lemma next_none mode fe pcs s:Holds mode fe pcs s->next mode fe pcs s=None->finished s=true.
Proof.
 intros[Settled Bounds];unfold next;destruct(D.choose(P.workers(project s)))as[w|]eqn:Choice.
 - destruct(D.selected(P.workers(project s))w Choice)as[t[At Active]].
   destruct(B.available mode fe pcs(project s)w t Bounds At Active)as[fine Fine].
   destruct(CachedPoolReferenceMacroAvailable.available mode fe pcs s w fine Settled Fine)as[out Run].
   rewrite Run;discriminate.
 - intro;rewrite <-CachedPoolReferenceCollected.finished_project;exact(D.none(P.workers(project s))Choice).
Qed.
Definition measure s:=CachedPoolInterleavingMeasure.measure(project s).
Lemma decreases mode fe pcs s w out:S.Settled s->M.tick mode fe pcs w s=Some out->measure out<measure s.
Proof.
 intros Settled Run;destruct(CachedPoolReferenceMacroCorrect.tick mode fe pcs s w out Settled Run)as[_ Fine].
 exact(CachedPoolInterleavingMeasure.tick mode fe pcs(project s)w(project out)Fine).
Qed.
Inductive Runs mode fe pcs:State->State->Prop:=
 |refl:forall s,Runs mode fe pcs s s
 |step:forall s mid out w,M.tick mode fe pcs w s=Some mid->Runs mode fe pcs mid out->Runs mode fe pcs s out.
Fixpoint drive mode fe pcs fuel s:=match fuel with 0=>s|S fuel=>match next mode fe pcs s with
 |None=>s|Some out=>drive mode fe pcs fuel out end end.
Theorem trace mode fe pcs fuel:forall s,Runs mode fe pcs s(drive mode fe pcs fuel s).
Proof.
 induction fuel;intro s;[constructor|cbn[drive];destruct(next mode fe pcs s)as[out|]eqn:Next;[|constructor]].
 destruct(next_step mode fe pcs s out Next)as[w Tick];eapply step;[exact Tick|apply IHfuel].
Qed.
Theorem terminated mode fe pcs fuel:forall s,measure s<=fuel->Holds mode fe pcs s->finished(drive mode fe pcs fuel s)=true.
Proof.
 induction fuel;intros s Bound Valid;cbn[drive].
 - destruct(next mode fe pcs s)as[out|]eqn:Next.
   + destruct(next_step mode fe pcs s out Next)as[w Tick];pose proof(decreases mode fe pcs s w out(proj1 Valid)Tick);lia.
   + exact(next_none mode fe pcs s Valid Next).
 - destruct(next mode fe pcs s)as[out|]eqn:Next.
   + destruct(next_step mode fe pcs s out Next)as[w Tick];apply IHfuel.
     * pose proof(decreases mode fe pcs s w out(proj1 Valid)Tick);lia.
     * exact(preserves mode fe pcs s w out Valid Tick).
   + exact(next_none mode fe pcs s Valid Next).
Qed.
Definition execute mode fe pcs count:=drive mode fe pcs(measure(initial count(length pcs)))(initial count(length pcs)).
Theorem complete mode fe pcs count:Runs mode fe pcs(initial count(length pcs))(execute mode fe pcs count) /\
 finished(execute mode fe pcs count)=true.
Proof. split;[apply trace|apply terminated;[lia|apply initial_holds]]. Qed.
End CachedPoolReferenceDrive.
Print Assumptions CachedPoolReferenceDrive.complete.
