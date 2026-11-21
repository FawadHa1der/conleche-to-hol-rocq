(** Clock reads, ordered task creation/waits and worker reference steps all
    preserve the exact correspondence between recorded statistics and rows. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolTimedTasks SourcePoolTimedCounts SourceDiagnosticPoolTasks
 SourceDiagnosticPoolReferences SourceDiagnosticPoolInterleaving SourceStats ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolTimedInvariant.
Module T:=SourcePoolTimedTasks.
Module C:=SourcePoolTimedCounts.
Module Q:=SourceDiagnosticPoolReferences.
Module P:=SourceDiagnosticPoolInterleaving.
Module B:=SourceDiagnosticPoolTasks.
Module S:=SourceStats.
Lemma local_replace xs ys:Forall2 C.Count xs ys->
 forall w old next,nth_error ys w=Some old->S.n(T.stats next)=S.n(T.stats old)->
 Forall2 C.Count xs(ExportRoundsSet.set T.Worker ys w next).
Proof.
 intro All;induction All;intros[|w]old next At Same;try discriminate;
 cbn[ExportRoundsSet.set];cbn[nth_error]in At.
 - inversion At;subst old;constructor;[unfold C.Count;rewrite Same;exact H|exact All].
 - constructor;[exact H|eapply IHAll;[exact At|exact Same]].
Qed.
Lemma keep_local s w old next:C.Balanced s->nth_error(T.locals s)w=Some old->
 S.n(T.stats next)=S.n(T.stats old)->C.Balanced(T.withLocal s w next).
Proof.
 intros All At Same;unfold C.Balanced,T.withLocal;cbn[T.tasks T.locals].
 exact(local_replace _ _ All w old next At Same).
Qed.
Theorem initial count n:C.Balanced(T.initial count n).
Proof.
 unfold C.Balanced,T.initial,B.initial,Q.initial;cbn[T.tasks T.locals B.pool Q.workers].
 induction count;cbn[repeat];constructor;[reflexivity|exact IHcount].
Qed.
Theorem before_clock w now s out:C.Balanced s->T.beforeClock w now s=Some out->C.Balanced out.
Proof.
 intros All Run;unfold T.beforeClock in Run;destruct(w<?B.spawned(T.tasks s));[|discriminate].
 destruct(nth_error(Q.workers(B.pool(T.tasks s)))w)as[t|];[|discriminate].
 destruct(nth_error(T.locals s)w)as[[time stats]|]eqn:At;[|discriminate].
 destruct(Q.control t)as[p| |k|k obs r];[destruct p| | |];destruct time;
 cbn[T.timing T.stats]in Run;try discriminate.
 destruct(k<?observed);[|discriminate];inversion Run;subst out.
 exact(keep_local s w(T.mkWorker T.Fresh stats)(T.mkWorker(T.Started k now)stats)All At eq_refl).
Qed.
Theorem after_clock w now s out:C.Balanced s->T.afterClock w now s=Some out->C.Balanced out.
Proof.
 intros All Run;unfold T.afterClock in Run.
 destruct(nth_error(Q.workers(B.pool(T.tasks s)))w)as[t|];[|discriminate].
 destruct(nth_error(T.locals s)w)as[[time stats]|]eqn:At;[|discriminate].
 destruct(Q.control t)as[p| |k|k obs r];[destruct p| | |];destruct time;
 cbn[T.timing T.stats]in Run;try discriminate.
 destruct(k=?k0);[|discriminate];inversion Run;subst out.
 exact(keep_local s w(T.mkWorker(T.Started k0 ts)stats)(T.mkWorker(T.Measured k ts now)stats)All At eq_refl).
Qed.
Theorem step core fe pcs action s out:C.Balanced s->T.step core fe pcs action s=Some out->C.Balanced out.
Proof.
 intros All;unfold T.step;destruct(T.phase s);destruct action;intro Run;try discriminate.
 - inversion Run;subst out;exact All.
 - unfold B.spawn in Run;destruct(B.waiting(T.tasks s));[discriminate|].
   destruct(B.spawned(T.tasks s)<?length(Q.workers(B.pool(T.tasks s))));inversion Run;subst out;exact All.
 - unfold B.wait in Run;destruct(B.waiting(T.tasks s));[|discriminate].
   destruct(nth_error(Q.workers(B.pool(T.tasks s)))(B.joined(T.tasks s)))as[t|];[|discriminate].
   destruct(Q.done t);[|discriminate];inversion Run;subst out;exact All.
 - exact(C.advance core fe pcs w s out All Run).
 - exact(before_clock w now s out All Run).
 - exact(after_clock w now s out All Run).
 - destruct(B.finish pcs(T.tasks s));[|discriminate];destruct(forallb T.fresh(T.locals s));[|discriminate].
   inversion Run;subst out;exact All.
Qed.
Theorem runs core fe pcs s events out:T.Runs core fe pcs s events out->C.Balanced s->C.Balanced out.
Proof. intro Run;induction Run;intro All;[exact All|apply IHRun;eapply step;[exact All|exact H]]. Qed.
Theorem initial_runs core fe pcs count events out:
 T.Runs core fe pcs(T.initial count(length pcs))events out->C.Balanced out.
Proof. intro Run;exact(runs core fe pcs _ _ _ Run(initial count(length pcs))). Qed.
End SourcePoolTimedInvariant.
Print Assumptions SourcePoolTimedInvariant.initial_runs.
