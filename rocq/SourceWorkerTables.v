(** Every output table of every accepting actual worker has an owner
    constant in that same output, as required by the source commit guard. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceRecordInstall SourceValueInstall SourceWorkerView SourceWorkerResult
 CachedState CachedTableOrigins CachedImmediateTables.
Import ListNotations.
Unset Implicit Arguments.
Module SourceWorkerTables.
Import BlockInstallation CachedState CachedTableOrigins.
Theorem install mode fuel pins W d L Q vg:tabs W=[]->
 SourceRecordInstall.installStep mode fuel pins W d=ret(L,Q,vg)->
 forall t,In t Q->In(pt_structName t)(map ci_name L).
Proof.
 intros Empty Run;unfold SourceRecordInstall.installStep in Run.
 destruct(SourceValueInstall.valueStep W d)as[[e|[ci group]]|];try discriminate.
 - inversion Run;subst L Q vg;intros t Member;contradiction.
 - destruct(SourceRecordInstall.immediate mode fuel pins W d empty)as[e|[next post]]eqn:Immediate;[discriminate|].
   inversion Run;subst L Q vg;intros t Member.
   pose proof(CachedImmediateTables.step mode fuel pins W d Empty empty next post Immediate)as Owned.
   rewrite map_rev.
   apply (proj1 (in_rev (map ci_name (env_consts (SourceIndex.environment next))) (pt_structName t))).
   apply Owned.
   exact (proj2 (in_rev (env_tables (SourceIndex.environment next)) t) Member).
Qed.
Theorem worker mode fuel pins missing ds hash B slots vis k d v L Q vg:
 nth_error ds k=Some d->nth_error vis k=Some v->
 SourceWorkerResult.workerRes mode fuel pins missing ds hash B slots vis k=ret(L,Q,vg)->
 forall t,In t Q->In(pt_structName t)(map ci_name L).
Proof.
 intros Decl Counter Run;rewrite(SourceWorkerResult.at_record _ _ _ _ _ _ _ _ _ _ _ _ Decl Counter)in Run.
 exact(install mode fuel pins (SourceWorkerView.make hash B slots v) d L Q vg eq_refl Run).
Qed.
End SourceWorkerTables.
Print Assumptions SourceWorkerTables.worker.
