(** Actual lazy delta branches: stored-value caches are probed before cheap
    core normalization; the both arm probes both values even if one is absent. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreReduction CoreDefEq CoreKnot
  ResultRefinement EqualityRefinement CoreFuelMonotonicity SourceFrame SourceScopes CachedState CachedInvariant
  CachedCoreCalls CachedFramedCalls CachedCoreStep CachedQuickEquality CachedNormalFrames.
Unset Implicit Arguments.
Module CachedDeltaBranches.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement CoreDefEq.
Definition Framed d q:=match q with Cont a b=>Frame d a /\Frame d b|_=>True end.
Definition quickI mode r d a b:CheckCM DeltaStep:=bindC(CachedQuickEquality.quickI mode r d a b)(fun q=>
  retC(match q with Some true=>Eq|Some false=>Diff|None=>Cont a b end)).
Definition leftI mode r fe d a b:CheckCM DeltaStep:=bindC(CachedCoreCalls.unfoldDefinitionI fe a)(fun o=>match o with
  |Some a2=>bindC(CachedCoreCalls.whnfCore r true d a2)(fun a3=>quickI mode r d a3 b)|None=>retC Unknown end).
Definition rightI mode r fe d a b:CheckCM DeltaStep:=bindC(CachedCoreCalls.unfoldDefinitionI fe b)(fun o=>match o with
  |Some b2=>bindC(CachedCoreCalls.whnfCore r true d b2)(fun b3=>quickI mode r d a b3)|None=>retC Unknown end).
Definition bothI mode r fe d a b:CheckCM DeltaStep:=
  bindC(CachedCoreCalls.unfoldDefinitionI fe a)(fun oa=>bindC(CachedCoreCalls.unfoldDefinitionI fe b)(fun ob=>match oa,ob with
  |Some a2,Some b2=>bindC(CachedCoreCalls.whnfCore r true d a2)(fun a3=>
    bindC(CachedCoreCalls.whnfCore r true d b2)(fun b3=>quickI mode r d a3 b3))|_,_=>retC Unknown end)).
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Hypothesis scopes:SourceScopes.Scoped env.
Lemma quick_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->quickI mode r d a b s=ret(v,out) ->
  CSOK mode env out /\Framed d v /\exists fuel,deltaQuick mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold quickI,bindC in hr;apply bind_ok in hr as[[q post][hq hr]];cbn[fst snd]in hr;inversion hr;subst.
  destruct(CachedQuickEquality.simulation mode env r calls s d a b q out hs ha hb hq)as[ho[f hp]].
  split;[exact ho|split;[destruct q as[[]|];cbn[Framed];auto|exists f;unfold deltaQuick;rewrite hp;reflexivity]].
Qed.
Theorem left_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->leftI mode r fe d a b s=ret(v,out) ->
  CSOK mode env out /\Framed d v /\exists fuel,deltaLeft mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold leftI,bindC in hr;unfold deltaLeft.
  destruct(CachedCoreCalls.unfolding mode env fe lookup s a hs)as[s1[hd hs1]];rewrite hd in hr;cbn[bind ret fst snd]in hr.
  destruct(CoreReduction.unfoldDefinition env a)as[a2|]eqn:hdelta;
    [|inversion hr;subst;split;[exact hs1|split;[exact I|exists 0;reflexivity]]].
  apply bind_ok in hr as[[a3 s2][hc hr]];cbn[fst snd]in hr.
  destruct(CachedCoreStep.core_call mode env r calls true s1 d a2 a3 s2 hs1(CachedNormalFrames.delta env scopes d a a2 ha hdelta)hc)as[hs2[ha3[fc hpc]]].
  destruct(quick_simulation s2 d a3 b v out hs2 ha3 hb hr)as[ho[hfv[fq hpq]]].
  split;[exact ho|split;[exact hfv|exists(Nat.max fc fq)]].
  rewrite(core_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc fq)(Nat.le_max_l fc fq)mode)true env d a2 a3 hpc);cbn[bind ret].
  exact(EqualityRefinement.delta_quick _ _(CoreFuelMonotonicity.all_slots fq(Nat.max fc fq)(Nat.le_max_r fc fq)mode)mode env d a3 b v hpq).
Qed.
Theorem right_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->rightI mode r fe d a b s=ret(v,out) ->
  CSOK mode env out /\Framed d v /\exists fuel,deltaRight mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold rightI,bindC in hr;unfold deltaRight.
  destruct(CachedCoreCalls.unfolding mode env fe lookup s b hs)as[s1[hd hs1]];rewrite hd in hr;cbn[bind ret fst snd]in hr.
  destruct(CoreReduction.unfoldDefinition env b)as[b2|]eqn:hdelta;
    [|inversion hr;subst;split;[exact hs1|split;[exact I|exists 0;reflexivity]]].
  apply bind_ok in hr as[[b3 s2][hc hr]];cbn[fst snd]in hr.
  destruct(CachedCoreStep.core_call mode env r calls true s1 d b2 b3 s2 hs1(CachedNormalFrames.delta env scopes d b b2 hb hdelta)hc)as[hs2[hb3[fc hpc]]].
  destruct(quick_simulation s2 d a b3 v out hs2 ha hb3 hr)as[ho[hfv[fq hpq]]].
  split;[exact ho|split;[exact hfv|exists(Nat.max fc fq)]].
  rewrite(core_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc fq)(Nat.le_max_l fc fq)mode)true env d b2 b3 hpc);cbn[bind ret].
  exact(EqualityRefinement.delta_quick _ _(CoreFuelMonotonicity.all_slots fq(Nat.max fc fq)(Nat.le_max_r fc fq)mode)mode env d a b3 v hpq).
Qed.
Theorem both_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->bothI mode r fe d a b s=ret(v,out) ->
  CSOK mode env out /\Framed d v /\exists fuel,deltaBoth mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold bothI,bindC in hr;unfold deltaBoth.
  destruct(CachedCoreCalls.unfolding mode env fe lookup s a hs)as[s1[hda hs1]];rewrite hda in hr;cbn[bind ret fst snd]in hr.
  destruct(CachedCoreCalls.unfolding mode env fe lookup s1 b hs1)as[s2[hdb hs2]];rewrite hdb in hr;cbn[bind ret fst snd]in hr.
  destruct(CoreReduction.unfoldDefinition env a)as[a2|]eqn:hda2;
    [|inversion hr;subst;split;[exact hs2|split;[exact I|exists 0;reflexivity]]].
  destruct(CoreReduction.unfoldDefinition env b)as[b2|]eqn:hdb2;
    [|inversion hr;subst;split;[exact hs2|split;[exact I|exists 0;reflexivity]]].
  apply bind_ok in hr as[[a3 s3][hca hr]];cbn[fst snd]in hr.
  destruct(CachedCoreStep.core_call mode env r calls true s2 d a2 a3 s3 hs2(CachedNormalFrames.delta env scopes d a a2 ha hda2)hca)as[hs3[ha3[fa hpa]]].
  apply bind_ok in hr as[[b3 s4][hcb hr]];cbn[fst snd]in hr.
  destruct(CachedCoreStep.core_call mode env r calls true s3 d b2 b3 s4 hs3(CachedNormalFrames.delta env scopes d b b2 hb hdb2)hcb)as[hs4[hb3[fb hpb]]].
  destruct(quick_simulation s4 d a3 b3 v out hs4 ha3 hb3 hr)as[ho[hfv[fq hpq]]].
  split;[exact ho|split;[exact hfv|exists(Nat.max fa(Nat.max fb fq))]].
  rewrite(core_refines _ _(CoreFuelMonotonicity.all_slots fa(Nat.max fa(Nat.max fb fq))ltac:(lia)mode)true env d a2 a3 hpa);cbn[bind ret].
  rewrite(core_refines _ _(CoreFuelMonotonicity.all_slots fb(Nat.max fa(Nat.max fb fq))ltac:(lia)mode)true env d b2 b3 hpb);cbn[bind ret].
  exact(EqualityRefinement.delta_quick _ _(CoreFuelMonotonicity.all_slots fq(Nat.max fa(Nat.max fb fq))ltac:(lia)mode)mode env d a3 b3 v hpq).
Qed.
End Simulation.
End CachedDeltaBranches.
Print Assumptions CachedDeltaBranches.both_simulation.
