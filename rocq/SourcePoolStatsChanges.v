(** The exact statistics update made by a timed worker publication.
    Other clock and task steps leave all worker statistics unchanged. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolTimedTasks SourcePoolTimedCounts SourceDiagnosticPoolTasks
 SourceDiagnosticPoolReferences SourceDiagnosticPoolInterleaving SourceStats ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolStatsChanges.
Module T:=SourcePoolTimedTasks.
Module B:=SourceDiagnosticPoolTasks.
Module Q:=SourceDiagnosticPoolReferences.
Module P:=SourceDiagnosticPoolInterleaving.
Module S:=SourceStats.
Record Sample:=mkSample{index:nat;started:nat;ended:nat}.
Definition apply_sample stats sample:=S.add stats(index sample)(started sample)(ended sample).
Definition update control timing:=match control,timing with
 |Q.Plain(P.Published k _ _),T.Measured _ ts te=>Some(mkSample k ts te)|_,_=>None end.
Definition samples w s:=match nth_error(Q.workers(B.pool(T.tasks s)))w,nth_error(T.locals s)w with
 |Some worker,Some local=>update(Q.control worker)(T.timing local)|_,_=>None end.
Definition stats s:=map T.stats(T.locals s).
Definition change w sample s:=match nth_error(stats s)w with
 |Some old=>ExportRoundsSet.set S.WStats(stats s)w(apply_sample old sample)|None=>stats s end.
Lemma map_set A B(f:A->B)xs w value:map f(ExportRoundsSet.set A xs w value)=ExportRoundsSet.set B(map f xs)w(f value).
Proof. revert w;induction xs;intros[|w];cbn[map ExportRoundsSet.set];try reflexivity;f_equal;apply IHxs. Qed.
Lemma map_lookup A B(f:A->B)xs w value:nth_error xs w=Some value->nth_error(map f xs)w=Some(f value).
Proof. intro Get;rewrite nth_error_map,Get;reflexivity. Qed.
Lemma local_same s w old next:nth_error(T.locals s)w=Some old->T.stats next=T.stats old->stats(T.withLocal s w next)=stats s.
Proof.
 intros Get Equal;unfold stats,T.withLocal;cbn[T.locals];rewrite map_set,Equal.
 apply SourcePoolTimedCounts.set_same;exact(map_lookup _ _ T.stats _ _ _ Get).
Qed.
Theorem advance core fe pcs w s out:T.advance core fe pcs w s=Some out->
 stats out=match samples w s with Some sample=>change w sample s|None=>stats s end.
Proof.
 unfold T.advance,samples;destruct(nth_error(Q.workers(B.pool(T.tasks s)))w)as[worker|]eqn:Worker;[|discriminate].
 destruct(nth_error(T.locals s)w)as[local|]eqn:Local;[|discriminate].
 destruct(T.allowed(Q.control worker)(T.timing local));[|discriminate].
 destruct(B.advance core fe pcs w(T.tasks s));intro Run;inversion Run;subst out.
 unfold change,stats;cbn[T.locals];rewrite map_set.
 pose proof(map_lookup _ _ T.stats _ _ _ Local)as Get;rewrite Get.
 destruct worker as[fuel control claims rows];destruct local as[time statistics].
 destruct control as[p| |k|k observed result];[destruct p| | |];destruct time;
 cbn[Q.control T.account T.timing T.stats update apply_sample index started ended];try reflexivity.
 all:apply SourcePoolTimedCounts.set_same;exact Get.
Qed.
Theorem other core fe pcs action s out:(forall w,action<>T.Advance w)->
 T.step core fe pcs action s=Some out->stats out=stats s.
Proof.
 intros Other Run;unfold T.step in Run;destruct(T.phase s);destruct action;try discriminate.
 all:try solve[exfalso;apply(Other w);reflexivity].
 all:try solve[inversion Run;reflexivity].
 all:cbv beta iota zeta delta[T.beforeClock T.afterClock option_map]in Run.
 all:repeat match goal with H:context[match ?x with _=>_ end]|-_=>destruct x eqn:?;cbn[option_map]in H end;try discriminate.
 all:repeat match goal with H:Some _=Some _|-_=>injection H;intros;clear H;subst end.
 all:try reflexivity.
 all:eapply local_same;[eassumption|reflexivity].
Qed.
End SourcePoolStatsChanges.
Print Assumptions SourcePoolStatsChanges.advance.
Print Assumptions SourcePoolStatsChanges.other.
