(** Any normally completed interleaving returns the exact rich serial
    verdict, including the first failure's full message and fold position.
    This uses computed-row coherence, not injectivity of error erasure. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax CachedPending CachedExecutable CachedPoolResults CachedPoolInterleaving
 CachedPoolInterleavingCollected SourceDiagnosticCore SourceDiagnosticFailure SourceDiagnosticCheckFold
 SourceDiagnosticPoolResults SourceDiagnosticPoolCoherence SourceDiagnosticPoolInterleaving
 SourceDiagnosticPoolProjection SourceDiagnosticPoolRows SourceDiagnosticPoolTable.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolCollected.
Module E:=SourceDiagnosticPoolInterleaving.
Module Old:=CachedPoolInterleaving.
Module F:=SourceDiagnosticFailure.
Definition table(pcs:list CachedPending.Pending)s:=CachedPoolResults.merge(F.Result nat)(repeat None(length pcs))(E.groups s).
Definition collect pcs s:=SourceDiagnosticPoolResults.collect pcs(table pcs s)0.
Lemma done_erasure t:Old.done(E.eraseWorker t)=E.done t.
Proof. destruct t as[fuel stage history result];destruct stage;reflexivity. Qed.
Lemma finished_erasure s:Old.finished(E.erase s)=E.finished s.
Proof.
 unfold Old.finished,E.finished,E.erase;cbn[Old.workers].
 induction(E.workers s);cbn[map forallb];[reflexivity|rewrite done_erasure,IHl;reflexivity].
Qed.
Lemma groups_erasure s:map E.eraseRows(E.groups s)=Old.groups(E.erase s).
Proof. unfold E.groups,Old.groups,E.erase;cbn[Old.workers];rewrite map_rev,!map_map;reflexivity. Qed.
Theorem collect_erasure pcs s:F.eraseResult(collect pcs s)=CachedPoolInterleavingCollected.collect pcs(E.erase s).
Proof.
 unfold collect,CachedPoolInterleavingCollected.collect;rewrite SourceDiagnosticPoolResults.collect_erasure.
 unfold table;rewrite CachedPoolResults.merge_map,map_repeat.
 change(CachedPending.collect pcs
 (CachedPoolResults.merge(CachedPending.Result nat)(repeat None(length pcs))(map E.eraseRows(E.groups s)))0=
 CachedPending.collect pcs(CachedPoolResults.merge(CachedPending.Result nat)(repeat None(length pcs))(Old.groups(E.erase s)))0).
 rewrite groups_erasure;reflexivity.
Qed.
Section Related.
Variables(mode:CheckMode)(core:SourceIndex.SourceIndex.Indexed->SourceDiagnosticCore.CoreFns).
Hypothesis related:forall fe,SourceDiagnosticCore.Related(core fe)(CachedExecutable.core mode fe).
Theorem exact fe pcs count out:0<count->
 E.Runs core fe pcs(E.initial count(length pcs))out->E.finished out=true->
 collect pcs out=SourceDiagnosticCheckFold.walk core fe pcs.
Proof.
 intros Positive Run Finished;apply SourceDiagnosticPoolCoherence.from_erased_completion.
 - apply SourceDiagnosticPoolTable.sound;unfold table;apply SourceDiagnosticPoolTable.merge;
   [|apply SourceDiagnosticPoolTable.empty].
   apply Forall_forall;intros rows Inside.
   apply(SourceDiagnosticPoolRows.groups_good core fe pcs out);[|exact Inside].
   exact(SourceDiagnosticPoolRows.runs_good core fe pcs _ out Run(SourceDiagnosticPoolRows.initial_good core fe pcs count)).
 - change(F.eraseResult(collect pcs out)=F.eraseResult(SourceDiagnosticCheckFold.walk core fe pcs));rewrite collect_erasure.
   pose proof(SourceDiagnosticPoolProjection.runs mode core related fe pcs _ out Run)as Coarse.
   rewrite E.erase_initial in Coarse.
   rewrite(CachedPoolInterleavingCollected.exact mode fe pcs count(E.erase out)Positive Coarse
     ltac:(rewrite finished_erasure;exact Finished)).
   symmetry;apply SourceDiagnosticCheckFold.walk_erasure;exact related.
Qed.
End Related.
End SourceDiagnosticPoolCollected.
Print Assumptions SourceDiagnosticPoolCollected.exact.
