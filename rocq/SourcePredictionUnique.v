(** Successful actual phase-A prefixes have distinct predicted names.
    Static backing and uniqueness come from the complete cached fold. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceEnvironmentPrefix SourceStaticClosure
 SourceRecordInstall CachedInstallDriver CachedGeneralInstall SourcePredictionOrder
 SourcePredictionAssembly SourcePredictionCoverage.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePredictionUnique.
Lemma make_environment env:SourceIndex.environment(SourceIndex.make env)=env.
Proof. unfold SourceIndex.make;rewrite SourceIndex.build_spec;reflexivity. Qed.
Theorem accepted mode fuel pins ds out:
 CachedInstallDriver.install(SourceRecordInstall.immediate mode fuel pins)ds CachedInstallDriver.initial=inr out->
 NoDup(SourcePredictionOrder.ordered ds).
Proof.
 intro Run;pose proof(SourcePredictionOrder.installed mode fuel pins ds out Run)as Names.
 destruct(CachedGeneralInstall.install ds mode fuel pins 0 Env_empty[]out
  SourceStaticClosure.empty(ltac:(constructor))Run)as[env[Indexed[Static[Extends Unique]]]].
 rewrite Indexed,make_environment in Names.
 rewrite<-(rev_involutive(SourcePredictionOrder.ordered ds));apply NoDup_rev;rewrite<-Names;exact Unique.
Qed.
Theorem actual_slots mode fuel pins ds out hash parts:0<parts->
 CachedInstallDriver.install(SourceRecordInstall.immediate mode fuel pins)ds CachedInstallDriver.initial=inr out->
 NoDup(map fst(SourcePredictionAssembly.globalSlots(SourcePredictionAssembly.assemble(SourcePredictionCoverage.predictions ds hash parts)))).
Proof.
 intros Parts Run;rewrite(SourcePredictionOrder.names_actual ds hash parts Parts);eapply accepted;exact Run.
Qed.
End SourcePredictionUnique.
Print Assumptions SourcePredictionUnique.accepted.
Print Assumptions SourcePredictionUnique.actual_slots.
