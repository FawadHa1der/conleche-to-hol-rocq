(** Worker clocks at scheduling boundaries. A completed check retains its
    measured interval until publication; all other controls are fresh.
    This invariant supports construction of an actual timed schedule. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolTimedTasks SourcePoolTimedCounts
 SourceDiagnosticPoolTasks SourceDiagnosticPoolReferences SourceDiagnosticPoolInterleaving ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolTimedCanonical.
Module T:=SourcePoolTimedTasks.
Module B:=SourceDiagnosticPoolTasks.
Module Q:=SourceDiagnosticPoolReferences.
Module P:=SourceDiagnosticPoolInterleaving.
Module C:=SourcePoolTimedCounts.
Definition Time control time:=match control with
 |Q.Plain(P.Computed k _ _)|Q.Plain(P.Published k _ _)|Q.Lowering k _ _=>
   exists ts te,time=T.Measured k ts te
 |_=>time=T.Fresh end.
Definition Pair worker local:=Time(Q.control worker)(T.timing local).
Definition Good s:=Forall2 Pair(Q.workers(B.pool(T.tasks s)))(T.locals s).
Definition checking control:=match control with Q.Plain(P.Read k observed)=>k<?observed|_=>false end.
Theorem initial count n:Good(T.initial count n).
Proof.
 unfold Good,T.initial,B.initial,Q.initial;cbn[T.tasks T.locals B.pool Q.workers].
 induction count;cbn[repeat];constructor;[reflexivity|exact IHcount].
Qed.
Lemma lookup A B(Rel:A->B->Prop)xs ys:Forall2 Rel xs ys->
 forall w x,nth_error xs w=Some x->exists y,nth_error ys w=Some y /\ Rel x y.
Proof.
 intro All;induction All;intros[|w]a At;try discriminate;cbn[nth_error]in At.
 - inversion At;subst a;exists y;split;[reflexivity|exact H].
 - exact(IHAll w a At).
Qed.
Theorem allowed control time:Time control time->checking control=false->T.allowed control time=true.
Proof.
 destruct control as[p| |k|k observed result];[destruct p| | |];
 cbn[Time checking];intro TimeOk;
 try(match type of TimeOk with ex _=>destruct TimeOk as[ts[te Equal]];subst time end);
 try(subst time);cbn[T.allowed];try rewrite Nat.eqb_refl;try reflexivity.
 intro Skip;rewrite Skip;reflexivity.
Qed.
Theorem tick core fe pcs w s out worker local:
 nth_error(Q.workers s)w=Some worker->Pair worker local->
 T.allowed(Q.control worker)(T.timing local)=true->Q.tick core fe pcs w s=Some out->
 exists next,Q.workers out=ExportRoundsSet.set Q.Worker(Q.workers s)w next /\
 Pair next(T.account(Q.control worker)local).
Proof.
 intros At Canonical Allowed Run;unfold Q.tick in Run;rewrite At in Run.
 destruct worker as[fuel control claims rows];destruct local as[time stats].
 unfold Pair in Canonical;cbn[Q.control T.timing]in Canonical,Allowed,Run.
 destruct control as[p| |k|k observed result];[destruct p| | |];
 cbn[Time]in Canonical;
 try(match type of Canonical with ex _=>destruct Canonical as[ts[te Equal]];subst time end);try(subst time).
 all:cbn[T.allowed]in Allowed;try rewrite Nat.eqb_refl in Allowed.
 all:repeat match type of Run with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn[option_map]in Run end;
 try discriminate.
 all:try congruence.
 all:injection Run;intro Equal;subst out;cbn[Q.workers Q.update Q.withNext Q.withLimit].
 all:first[
   eexists;split;[reflexivity|unfold Pair;cbn[Q.control T.account T.timing Time];eauto]
  |eexists;split;[symmetry;apply C.set_same;exact At|unfold Pair;cbn[Q.control T.account T.timing Time];eauto]].
Qed.
Theorem advance core fe pcs w s out:Good s->T.advance core fe pcs w s=Some out->Good out.
Proof.
 intros All Run;unfold T.advance in Run.
 destruct(nth_error(Q.workers(B.pool(T.tasks s)))w)as[worker|]eqn:At;[|discriminate].
 destruct(nth_error(T.locals s)w)as[local|]eqn:Local;[|discriminate].
 destruct(T.allowed(Q.control worker)(T.timing local))eqn:Allowed;[|discriminate].
 unfold B.advance in Run;destruct(w<?B.spawned(T.tasks s));[|discriminate].
 destruct(Q.tick core fe pcs w(B.pool(T.tasks s)))as[next|]eqn:Tick;[|discriminate].
 injection Run;intro Equal;subst out.
 destruct(tick core fe pcs w _ next worker local At(C.at_pair _ _ Pair _ _ All w worker local At Local)Allowed Tick)
 as[t[Workers Canonical]].
 unfold Good;cbn[T.tasks T.locals B.withPool B.pool];rewrite Workers.
 exact(C.set_pair _ _ Pair _ _ All w t(T.account(Q.control worker)local)Canonical).
Qed.
End SourcePoolTimedCanonical.
Print Assumptions SourcePoolTimedCanonical.tick.
Print Assumptions SourcePoolTimedCanonical.advance.
