(** The shared minimum update is the linearization point for a completed
    fresh check. The subsequent local append is unobservable to peers. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import CachedPoolInterleaving CachedPoolInterleavingValid
 CachedPoolSchedule CachedPoolOne CachedPoolResults ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolInterleavingRefinement.
Import CachedPoolInterleaving.
Lemma set_same A(ts:list A):forall w old,nth_error ts w=Some old->ExportRoundsSet.set A ts w old=ts.
Proof.
 induction ts as[|t ts IH];intros[|w]old At;try discriminate.
 - cbn[nth_error]in At;injection At;intro;subst;reflexivity.
 - cbn[nth_error]in At;cbn[ExportRoundsSet.set];f_equal;eapply IH;exact At.
Qed.
Lemma stutter s w old next:nth_error(workers s)w=Some old->projectWorker next=projectWorker old->
 project(update s w next)=project s.
Proof.
 intros At Same;rewrite project_update,Same;unfold CachedPoolSchedule.update.
 rewrite(set_same _ _ w(projectWorker old)(project_at s w old At)).
 destruct(project s);reflexivity.
Qed.
Theorem tick mode fe pcs s w out:valid mode fe pcs s->CachedPoolInterleaving.tick mode fe pcs w s=Some out->
 project out=project s \/ CachedPoolSchedule.tick mode fe pcs w(project s)=Some(project out).
Proof.
 intros Good Run;unfold CachedPoolInterleaving.tick in Run.
 destruct(nth_error(workers s)w)as[t|]eqn:At;[|discriminate].
 pose proof(CachedPoolInterleavingValid.worker_valid mode fe pcs s w t Good At)as Old.
 pose proof(project_at s w t At)as View.
 destruct t as[fuel stage history result];cbn[phase remaining claims rows]in Run.
 unfold validWorker in Old;cbn[phase]in Old.
 destruct stage as[|k|k observed|k observed r|k observed r|];[destruct fuel as[|fuel]| | | | |discriminate].
 - inversion Run;subst out;right;unfold CachedPoolSchedule.tick;rewrite View.
   cbn[projectWorker phase remaining claims rows CachedPoolSchedule.phase CachedPoolSchedule.remaining CachedPoolSchedule.claims CachedPoolSchedule.rows].
   rewrite project_update;reflexivity.
 - right;unfold CachedPoolSchedule.tick;rewrite View.
   cbn[projectWorker phase remaining claims rows CachedPoolSchedule.phase CachedPoolSchedule.remaining CachedPoolSchedule.claims CachedPoolSchedule.rows].
   change(CachedPoolSchedule.cursor(project s))with(cursor s).
   destruct(nth_error pcs(cursor s));inversion Run;subst out;
   unfold project;cbn[cursor limit workers CachedPoolSchedule.cursor CachedPoolSchedule.limit CachedPoolSchedule.workers];
   rewrite CachedPoolResults.set_map;reflexivity.
 - inversion Run;subst out;right;unfold CachedPoolSchedule.tick;rewrite View.
   cbn[projectWorker phase remaining claims rows CachedPoolSchedule.phase CachedPoolSchedule.remaining CachedPoolSchedule.claims CachedPoolSchedule.rows].
   rewrite project_update;reflexivity.
 - destruct(nth_error pcs k)as[pc|]eqn:Found;[|discriminate].
   destruct(k<?observed)eqn:Guard;inversion Run;subst out.
   + left;eapply stutter;[exact At|reflexivity].
   + right;unfold CachedPoolSchedule.tick;rewrite View.
     cbn[projectWorker phase remaining claims rows CachedPoolSchedule.phase CachedPoolSchedule.remaining CachedPoolSchedule.claims CachedPoolSchedule.rows].
     rewrite Found;unfold CachedPoolOne.raw;rewrite Guard;cbn[fst andb].
     unfold project,update;cbn[cursor limit workers CachedPoolSchedule.cursor CachedPoolSchedule.limit CachedPoolSchedule.workers];
     rewrite CachedPoolResults.set_map;reflexivity.
 - destruct Old as[pc[Found[Guard Value]]];inversion Run;subst out.
   right;unfold CachedPoolSchedule.tick;rewrite View.
   cbn[projectWorker phase remaining claims rows CachedPoolSchedule.phase CachedPoolSchedule.remaining CachedPoolSchedule.claims CachedPoolSchedule.rows].
   rewrite Found;unfold CachedPoolOne.raw;rewrite Guard;cbn[fst andb].
   unfold project;cbn[cursor limit workers CachedPoolSchedule.cursor CachedPoolSchedule.limit CachedPoolSchedule.workers];
   rewrite CachedPoolResults.set_map;subst r;unfold CachedPoolOne.lowered;reflexivity.
 - inversion Run;subst out;left;eapply stutter;[exact At|reflexivity].
Qed.
Theorem runs mode fe pcs s out:Runs mode fe pcs s out->valid mode fe pcs s->
 CachedPoolSchedule.Runs mode fe pcs(project s)(project out).
Proof.
 intro Trace;induction Trace;intro Good;[constructor|].
 pose proof(CachedPoolInterleavingValid.tick_valid mode fe pcs s w mid Good H)as Next.
 specialize(IHTrace Next);destruct(tick mode fe pcs s w mid Good H)as[Same|Step].
 - rewrite Same in IHTrace;exact IHTrace.
 - eapply CachedPoolSchedule.step;[exact Step|exact IHTrace].
Qed.
End CachedPoolInterleavingRefinement.
Print Assumptions CachedPoolInterleavingRefinement.runs.
