(** Complete cached head-normalization body: the actual self-tail loop is
    simulated at a finite common pure callback fuel, then the bulk/loop
    reproduction theorem yields an original source-core run. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreReduction CoreKnot
  ResultRefinement ReductionRefinement CoreFuelMonotonicity SourceFrame SourceScopes SpinalReduction
  SpinalCoreLoop CachedState CachedInvariant CachedCoreCalls CachedFramedCalls
  CachedStoredFrames CachedIotaFrames CachedSpinalReduction CachedCoreStep.
Unset Implicit Arguments.
Module CachedCoreLoop.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement SpinalReduction.
Local Opaque CoreReduction.whnfCoreLoopFuel.
Fixpoint loopI mode r fe cheap d budget e:CheckCM Expr:=match budget with
  |0=>fun _=>fail Internal CoreWhnfLoopFuel
  |S budget=>bindC(CachedCoreStep.stepI mode r fe cheap d e)(fun st=>match st with
    |Done v=>retC v|Continue next=>loopI mode r fe cheap d budget next end)end.
Definition bodyI mode r fe cheap d e:=loopI mode r fe cheap d CoreReduction.whnfCoreLoopFuel e.
Lemma step_refines:forall p q,CallsRefine p q ->forall mode env cheap d e,
  Refines(SpinalCoreLoop.step mode p env cheap d e)(SpinalCoreLoop.step mode q env cheap d e).
Proof.
  intros p q h mode env cheap d e;destruct e;cbn[SpinalCoreLoop.step];try(apply reflexive).
  - apply bind_refines;[eapply core_refines;exact h|intro].
    apply CachedSpinalReduction.step_refines;exact h.
  - apply bind_refines.
    + unfold SpinalCoreLoop.scrutinee;destruct cheap;[eapply core_refines|eapply normal_refines];exact h.
    + intro;apply bind_refines;[apply ReductionRefinement.projection;exact h|intro;apply reflexive].
Qed.
Lemma loop_refines:forall budget p q,CallsRefine p q ->forall mode env cheap d e,
  Refines(SpinalCoreLoop.loop mode p env cheap d budget e)(SpinalCoreLoop.loop mode q env cheap d budget e).
Proof.
  induction budget;intros;[apply reflexive|];cbn[SpinalCoreLoop.loop].
  apply bind_refines;[apply step_refines;exact H|intros[];cbn[run];[apply reflexive|apply IHbudget;exact H]].
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis projections:forall n i,SourceIndex.findProj fe n i=Env_findProj env n i.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis ruleScopes:CachedStoredFrames.RulesScope env.
Hypothesis rhsScopes:CachedIotaFrames.RhsScope env.
Theorem loop_simulation:forall budget s cheap d e v out,CSOK mode env s ->Frame d e ->
  loopI mode r fe cheap d budget e s=ret(v,out) ->CSOK mode env out /\Frame d v /\exists fuel,
    SpinalCoreLoop.loop mode(CoreKnot.pureKnot mode fuel)env cheap d budget e=ret v.
Proof.
  induction budget as[|budget ih];intros s cheap d e v out hs he hr;[discriminate|].
  cbn[loopI]in hr;unfold bindC in hr;apply bind_ok in hr as[[st post][hstep hr]];cbn[fst snd]in hr.
  destruct(CachedCoreStep.simulation mode env fe r lookup projections calls scopes ruleScopes rhsScopes s cheap d e st post hs he hstep)as[hp[hfst[fs hps]]].
  destruct st as[done|next].
  - inversion hr;subst;split;[exact hp|split;[exact hfst|exists fs]].
    cbn[SpinalCoreLoop.loop];rewrite hps;reflexivity.
  - destruct(ih post cheap d next v out hp hfst hr)as[ho[hfv[fr hpr]]].
    split;[exact ho|split;[exact hfv|exists(Nat.max fs fr)]].
    cbn[SpinalCoreLoop.loop].
    rewrite(step_refines _ _(CoreFuelMonotonicity.all_slots fs(Nat.max fs fr)(Nat.le_max_l fs fr)mode)mode env cheap d e(Continue next)hps);cbn[bind ret run].
    exact(loop_refines budget _ _(CoreFuelMonotonicity.all_slots fr(Nat.max fs fr)(Nat.le_max_r fs fr)mode)mode env cheap d next v hpr).
Qed.
Theorem reproduction:forall budget s cheap d e v out,CSOK mode env s ->Frame d e ->
  loopI mode r fe cheap d budget e s=ret(v,out) ->CSOK mode env out /\Frame d v /\exists fuel,
    CoreReduction.whnfCore(CoreKnot.pureKnot mode fuel)cheap env d e=ret v.
Proof.
  intros;destruct(loop_simulation budget s cheap d e v out H H0 H1)as[ho[hfv[f hf]]].
  split;[exact ho|split;[exact hfv|exact(SpinalCoreLoop.loop_reproduced budget mode f env cheap d e v hf)]].
Qed.
Theorem body_simulation:forall s cheap d e v out,CSOK mode env s ->Frame d e ->
  bodyI mode r fe cheap d e s=ret(v,out) ->CSOK mode env out /\Frame d v /\exists fuel,
    CoreReduction.whnfCore(CoreKnot.pureKnot mode fuel)cheap env d e=ret v.
Proof. intros;eapply reproduction;[exact H|exact H0|exact H1]. Qed.
End Simulation.
End CachedCoreLoop.
Print Assumptions CachedCoreLoop.body_simulation.
