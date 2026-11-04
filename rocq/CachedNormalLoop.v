(** Actual cached weak-head normalization loop: core first, native Nat
    before delta, and exact self-tail continuation. Successful runs preserve
    complete CSOK and are reproduced by the original pure whnf slot. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreNative CoreReduction CoreKnot
  ResultRefinement MajorRefinement ReductionRefinement CoreFuelMonotonicity SourceFrame SourceScopes
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedCoreStep CachedNative CachedNormalFrames.
Unset Implicit Arguments.
Module CachedNormalLoop.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement.
Local Opaque CoreReduction.whnfLoopFuel.
Definition stepI r fe d(k:Expr->CheckCM Expr)e:CheckCM Expr:=
  bindC(CachedCoreCalls.whnfCore r false d e)(fun e1=>
  bindC(CachedNative.reduceNatI r fe d e1)(fun native=>match native with
    |Some e2=>k e2|None=>bindC(CachedCoreCalls.unfoldDefinitionI fe e1)(fun delta=>
      match delta with Some e2=>k e2|None=>retC e1 end)end)).
Fixpoint loopI r fe d budget e:CheckCM Expr:=match budget with
  |0=>fun _=>fail Internal CoreWhnfLoopFuel|S n=>stepI r fe d(loopI r fe d n)e end.
Definition bodyI r fe d e:=loopI r fe d CoreReduction.whnfLoopFuel e.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Hypothesis scopes:SourceScopes.Scoped env.
Theorem loop_simulation:forall budget s d e v out,CSOK mode env s ->Frame d e ->
  loopI r fe d budget e s=ret(v,out) ->CSOK mode env out /\Frame d v /\exists fuel,
    CoreReduction.whnfLoop(CoreKnot.pureKnot mode fuel)env d budget e=ret v.
Proof.
  induction budget as[|budget ih];intros s d e v out hs he hr;[discriminate|].
  cbn[loopI]in hr;unfold stepI,bindC in hr.
  apply bind_ok in hr as[[head s1][hc hr]];cbn[fst snd]in hr.
  destruct(CachedCoreStep.core_call mode env r calls false s d e head s1 hs he hc)as[hs1[hfh[fc hpc]]].
  apply bind_ok in hr as[[native s2][hn hr]];cbn[fst snd]in hr.
  destruct(CachedNative.simulation mode env r calls fe lookup s1 d head native s2 hs1 hfh hn)as[hs2[fn hpn]].
  destruct native as[term|].
  - pose proof(CachedNormalFrames.native _ env d head term hpn)as hft.
    destruct(ih s2 d term v out hs2 hft hr)as[ho[hfv[fr hpr]]].
    split;[exact ho|split;[exact hfv|exists(Nat.max fc(Nat.max fn fr))]].
    cbn[CoreReduction.whnfLoop];unfold CoreReduction.whnfStep.
    rewrite(core_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc(Nat.max fn fr))ltac:(lia)mode)false env d e head hpc);cbn[bind ret].
    rewrite(MajorRefinement.native _ _(checker_refines _ _(CoreFuelMonotonicity.all_slots fn(Nat.max fc(Nat.max fn fr))ltac:(lia)mode))env d head(Some term)hpn);cbn[bind ret].
    exact(ReductionRefinement.normal_loop _ _(CoreFuelMonotonicity.all_slots fr(Nat.max fc(Nat.max fn fr))ltac:(lia)mode)budget env d term v hpr).
  - destruct(CachedCoreCalls.unfolding mode env fe lookup s2 head hs2)as[s3[hd hs3]].
    rewrite hd in hr;cbn[bind ret fst snd]in hr;destruct(CoreReduction.unfoldDefinition env head)as[term|]eqn:hdelta.
    + pose proof(CachedNormalFrames.delta env scopes d head term hfh hdelta)as hft.
      destruct(ih s3 d term v out hs3 hft hr)as[ho[hfv[fr hpr]]].
      split;[exact ho|split;[exact hfv|exists(Nat.max fc(Nat.max fn fr))]].
      cbn[CoreReduction.whnfLoop];unfold CoreReduction.whnfStep.
      rewrite(core_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc(Nat.max fn fr))ltac:(lia)mode)false env d e head hpc);cbn[bind ret].
      rewrite(MajorRefinement.native _ _(checker_refines _ _(CoreFuelMonotonicity.all_slots fn(Nat.max fc(Nat.max fn fr))ltac:(lia)mode))env d head None hpn);cbn[bind ret];rewrite hdelta.
      exact(ReductionRefinement.normal_loop _ _(CoreFuelMonotonicity.all_slots fr(Nat.max fc(Nat.max fn fr))ltac:(lia)mode)budget env d term v hpr).
    + inversion hr;subst;split;[exact hs3|split;[exact hfh|exists(Nat.max fc fn)]].
      cbn[CoreReduction.whnfLoop];unfold CoreReduction.whnfStep.
      rewrite(core_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc fn)(Nat.le_max_l fc fn)mode)false env d e v hpc);cbn[bind ret].
      rewrite(MajorRefinement.native _ _(checker_refines _ _(CoreFuelMonotonicity.all_slots fn(Nat.max fc fn)(Nat.le_max_r fc fn)mode))env d v None hpn);cbn[bind ret];rewrite hdelta;reflexivity.
Qed.
Theorem body_simulation:forall s d e v out,CSOK mode env s ->Frame d e ->
  bodyI r fe d e s=ret(v,out) ->CSOK mode env out /\Frame d v /\exists fuel,
    CoreReduction.whnf(CoreKnot.pureKnot mode fuel)env d e=ret v.
Proof.
  intros s d e v out hs he hr;destruct(loop_simulation CoreReduction.whnfLoopFuel s d e v out hs he hr)as[ho[hfv[f hf]]].
  split;[exact ho|split;[exact hfv|exists(S f)]].
  change(CoreReduction.whnfBody(CoreKnot.pureKnot mode f)env d e=ret v);exact hf.
Qed.
End Simulation.
End CachedNormalLoop.
Print Assumptions CachedNormalLoop.body_simulation.
