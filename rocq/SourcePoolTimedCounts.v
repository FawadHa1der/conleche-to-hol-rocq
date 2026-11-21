(** The source WStats count increases exactly when a computed result row is
    appended. Reference-protocol stutters and skipped checks add no record. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourcePoolTimedTasks SourceDiagnosticPoolReferences SourceDiagnosticPoolInterleaving
 SourceStats ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolTimedCounts.
Module Q:=SourceDiagnosticPoolReferences.
Module P:=SourceDiagnosticPoolInterleaving.
Module T:=SourcePoolTimedTasks.
Module S:=SourceStats.
Definition bump control:=match control with Q.Plain(P.Published _ _ _)=>1|_=>0 end.
Theorem account control worker:T.allowed control(T.timing worker)=true->
 S.n(T.stats(T.account control worker))=S.n(T.stats worker)+bump control.
Proof.
 destruct worker as[time stats];destruct control as[p| |k|k obs r];[destruct p| | |];
 destruct time;cbn[T.allowed T.timing T.account T.stats bump S.add S.n];intro Allowed;try discriminate;lia.
Qed.
Lemma set_same A(xs:list A):forall w x,nth_error xs w=Some x->ExportRoundsSet.set A xs w x=xs.
Proof.
 induction xs as[|a xs IH];intros[|w]x At;try discriminate;cbn[nth_error]in At;cbn[ExportRoundsSet.set].
 - inversion At;reflexivity.
 - f_equal;apply IH;exact At.
Qed.
Theorem rows core fe pcs w s out t:
 nth_error(Q.workers s)w=Some t->Q.tick core fe pcs w s=Some out->
 exists next,Q.workers out=ExportRoundsSet.set Q.Worker(Q.workers s)w next /\
 length(Q.rows next)=length(Q.rows t)+bump(Q.control t).
Proof.
 intros At Run;unfold Q.tick in Run;rewrite At in Run.
 destruct t as[fuel stage history result];cbn[Q.control Q.remaining Q.claims Q.rows]in Run.
 destruct stage as[p| |k|k observed r];[destruct p as[|k|k observed|k observed r|k observed r|]| | |];try discriminate.
 all:repeat match type of Run with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn in Run end;
 try discriminate;inversion Run;subst out;cbn[Q.workers Q.update Q.withNext Q.withLimit].
 all:first[
   eexists;split;[reflexivity|cbn[Q.rows Q.control bump];try rewrite app_length;cbn[length];lia]
  |eexists;split;[symmetry;apply set_same;exact At|cbn[Q.rows Q.control bump];lia]].
Qed.
Definition Count worker local:=S.n(T.stats local)=length(Q.rows worker).
Definition Balanced s:=Forall2 Count(Q.workers(SourceDiagnosticPoolTasks.SourceDiagnosticPoolTasks.pool(T.tasks s)))(T.locals s).
Lemma set_pair A B(Rel:A->B->Prop)xs ys:Forall2 Rel xs ys->
 forall w x y,Rel x y->Forall2 Rel(ExportRoundsSet.set A xs w x)(ExportRoundsSet.set B ys w y).
Proof.
 intro All;induction All;intros[|w]a b Pair;cbn[ExportRoundsSet.set];constructor;auto.
Qed.
Lemma at_pair A B(Rel:A->B->Prop)xs ys:Forall2 Rel xs ys->
 forall w x y,nth_error xs w=Some x->nth_error ys w=Some y->Rel x y.
Proof.
 intro All;induction All;intros[|w]a b X Y;try discriminate.
 - cbn[nth_error]in X,Y;inversion X;inversion Y;subst;assumption.
 - eapply IHAll;exact X||exact Y.
Qed.
Theorem advance core fe pcs w s out:Balanced s->T.advance core fe pcs w s=Some out->Balanced out.
Proof.
 intros BalancedS Run;unfold T.advance in Run.
 destruct(nth_error(Q.workers(SourceDiagnosticPoolTasks.SourceDiagnosticPoolTasks.pool(T.tasks s)))w)as[t|]eqn:At;[|discriminate].
 destruct(nth_error(T.locals s)w)as[local|]eqn:Local;[|discriminate].
 destruct(T.allowed(Q.control t)(T.timing local))eqn:Allowed;[|discriminate].
 unfold SourceDiagnosticPoolTasks.SourceDiagnosticPoolTasks.advance in Run.
 destruct(w<?SourceDiagnosticPoolTasks.SourceDiagnosticPoolTasks.spawned(T.tasks s));[|discriminate].
 destruct(Q.tick core fe pcs w(SourceDiagnosticPoolTasks.SourceDiagnosticPoolTasks.pool(T.tasks s)))as[p|]eqn:Tick;[|discriminate].
 inversion Run;subst out.
 destruct(rows core fe pcs w _ p t At Tick)as[next[Workers Size]].
 unfold Balanced;cbn[T.tasks T.locals SourceDiagnosticPoolTasks.SourceDiagnosticPoolTasks.withPool SourceDiagnosticPoolTasks.SourceDiagnosticPoolTasks.pool];rewrite Workers.
 apply set_pair;[exact BalancedS|].
 unfold Count;rewrite account by exact Allowed;rewrite Size.
 f_equal;exact(at_pair _ _ Count _ _ BalancedS w t local At Local).
Qed.
End SourcePoolTimedCounts.
Print Assumptions SourcePoolTimedCounts.rows.
Print Assumptions SourcePoolTimedCounts.advance.
