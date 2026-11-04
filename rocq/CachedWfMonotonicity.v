(** Fuel extension for all pure WF certificate stages, including false
    variant results. This permits one source fuel for a shared cached run. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement NatWfChecks.
Import ListNotations.
Unset Implicit Arguments.
Module CachedWfMonotonicity.
Import BlockInstallation ResultRefinement NatWfChecks.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Fuel.
Variables(mode:CheckMode)(f g:nat).
Hypothesis more:f<=g.
Let opsf:=CoreReduction.checkerOps(CoreKnot.pureKnot mode f).
Let opsg:=CoreReduction.checkerOps(CoreKnot.pureKnot mode g).
Theorem types:forall env pins,Refines(checkTypePins opsf env pins)(checkTypePins opsg env pins).
Proof.
  intros env pins;induction pins as[|[n ty]rest ih];[apply reflexive|].
  cbn[checkTypePins];apply bind_refines;
    [apply equal_refines,CoreFuelMonotonicity.all_slots;exact more|intro ok;destruct ok;[exact ih|apply reflexive]].
Qed.
Theorem certificates:forall env c value stmts proofs,
  Refines(checkDivModCerts opsf env c value stmts proofs)(checkDivModCerts opsg env c value stmts proofs).
Proof.
  intros env c value stmts;induction stmts as[|[hyps eqE]rest ih];intros[|proof proofs];try apply reflexive.
  cbn[checkDivModCerts];destruct(divModCertGuard env c value hyps eqE proof);[|apply reflexive].
  apply bind_refines;[apply full_refines,CoreFuelMonotonicity.all_slots;exact more|intro tp].
  apply bind_refines;[apply equal_refines,CoreFuelMonotonicity.all_slots;exact more|intro ok].
  destruct ok;[apply ih|apply reflexive].
Qed.
Theorem variant:forall env c value ps,Refines(checkDivModPinAt opsf env c value ps)(checkDivModPinAt opsg env c value ps).
Proof.
  intros;unfold checkDivModPinAt;apply bind_refines;[apply types|intros[];[|apply reflexive]].
  apply bind_refines;[apply equal_refines,CoreFuelMonotonicity.all_slots;exact more|intros[];[apply certificates|apply reflexive]].
Qed.
Theorem loop:forall env c value pins,Refines(checkDivModPinLoop opsf env c value pins)(checkDivModPinLoop opsg env c value pins).
Proof.
  intros env c value pins;induction pins as[|ps rest ih];[apply reflexive|].
  cbn[checkDivModPinLoop];destruct(divModPinGuard ps env c &&divModCertsGuard ps env c value);[|exact ih].
  apply bind_refines;[apply variant|intros[];[apply reflexive|exact ih]].
Qed.
Theorem check:forall pins env env2 c,Refines(checkDivModPin opsf pins env env2 c)(checkDivModPin opsg pins env env2 c).
Proof.
  intros;unfold checkDivModPin;destruct(divModEnvGuard env2 c);[|apply reflexive].
  destruct(Env_find env2 c)as[ci|];[destruct ci|];try apply reflexive;apply loop.
Qed.
End Fuel.
End CachedWfMonotonicity.
Print Assumptions CachedWfMonotonicity.loop.
