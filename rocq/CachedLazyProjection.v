(** Actual cached same-projection comparison: lazy head unfolding first,
    then certified field reduction on both sides, retaining the original
    comparison fallback whenever a projection declines. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreReduction CoreDefEq CoreKnot
  ResultRefinement ReductionRefinement EqualityRefinement CoreFuelMonotonicity SourceFrame SourceScopes
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedProjectionReduction CachedProjectionFrames
  CachedDeltaBranches CachedDeltaStep.
Unset Implicit Arguments.
Module CachedLazyProjection.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement CoreDefEq.
Local Opaque defeqLoopFuel.
Definition fallbackI mode r fe d sn i a b:CheckCM bool:=
  bindC(CachedProjectionReduction.reduceProjCoreI mode r fe d sn i a)(fun x=>match x with
  |Some x=>bindC(CachedProjectionReduction.reduceProjCoreI mode r fe d sn i b)(fun y=>match y with
    |Some y=>CachedCoreCalls.defeq r d x y|None=>CachedCoreCalls.defeq r d a b end)
  |None=>CachedCoreCalls.defeq r d a b end).
Definition fallback mode r env d sn i a b:Result bool:=x<-CoreReduction.reduceProjCore mode r env d sn i a;;match x with
  |Some x=>y<-CoreReduction.reduceProjCore mode r env d sn i b;;match y with
    |Some y=>CoreReduction.defeq r env d x y|None=>CoreReduction.defeq r env d a b end
  |None=>CoreReduction.defeq r env d a b end.
Fixpoint loopI mode r fe d sn i budget a b:CheckCM bool:=match budget with
  |0=>fun _=>fail Internal CoreWhnfLoopFuel
  |S n=>bindC(CachedDeltaStep.stepI mode r fe d a b)(fun q=>match q with
    |Cont a' b'=>loopI mode r fe d sn i n a' b'|Eq=>retC true|Diff|Unknown=>fallbackI mode r fe d sn i a b end)end.
Definition pairI mode r fe d a b:CheckCM bool:=match a,b with
  |EProj s1 i1 e1,EProj s2 i2 e2=>if Name_eqb s1 s2&&(i1=?i2)then loopI mode r fe d s1 i1 defeqLoopFuel e1 e2 else retC false
  |_,_=>retC false end.
Lemma fallback_refines:forall p q,CallsRefine p q ->forall mode env d sn i a b,
  Refines(fallback mode p env d sn i a b)(fallback mode q env d sn i a b).
Proof.
  intros;unfold fallback;apply bind_refines;[apply ReductionRefinement.projection;assumption|intro x;destruct x;[|steps]].
  apply bind_refines;[apply ReductionRefinement.projection;assumption|intro y;destruct y;steps].
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis projections:forall n i,SourceIndex.findProj fe n i=Env_findProj env n i.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Hypothesis scopes:SourceScopes.Scoped env.
Lemma project:forall s d sn i e v out,CSOK mode env s ->Frame d e ->
  CachedProjectionReduction.reduceProjCoreI mode r fe d sn i e s=ret(v,out) ->
  CSOK mode env out /\(match v with Some t=>Frame d t|None=>True end) /\exists fuel,
    CoreReduction.reduceProjCore mode(CoreKnot.pureKnot mode fuel)env d sn i e=ret v.
Proof.
  intros s d sn i e v out hs he hr;destruct(CachedProjectionReduction.simulation fe env lookup projections mode r calls s d sn i e v out hs he hr)as[ho[f hp]].
  split;[exact ho|split;[destruct v;[eapply CachedProjectionFrames.result_frame;[exact lookup|exact calls|exact hs|exact he|exact hr]|exact I]|exists f;exact hp]].
Qed.
Lemma fallback_simulation:forall s d sn i a b v out,CSOK mode env s ->Frame d a ->Frame d b ->fallbackI mode r fe d sn i a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,fallback mode(CoreKnot.pureKnot mode fuel)env d sn i a b=ret v.
Proof.
  intros s d sn i a b v out hs ha hb hr;unfold fallbackI,bindC in hr.
  apply bind_ok in hr as[[x s1][hx hr]];cbn[fst snd]in hr.
  destruct(project s d sn i a x s1 hs ha hx)as[hs1[hfx[fx hpx]]];destruct x as[x|].
  - apply bind_ok in hr as[[y s2][hy hr]];cbn[fst snd]in hr.
    destruct(project s1 d sn i b y s2 hs1 hb hy)as[hs2[hfy[fy hpy]]];destruct y as[y|].
    + destruct(CachedFramedCalls.comparison mode env r calls s2 d x y hs2 hfx hfy v out hr)as[ho[fc hpc]].
      split;[exact ho|exists(Nat.max fx(Nat.max fy fc))];unfold fallback.
      rewrite(ReductionRefinement.projection _ _(CoreFuelMonotonicity.all_slots fx(Nat.max fx(Nat.max fy fc))ltac:(lia)mode)mode env d sn i a(Some x)hpx);cbn[bind ret].
      rewrite(ReductionRefinement.projection _ _(CoreFuelMonotonicity.all_slots fy(Nat.max fx(Nat.max fy fc))ltac:(lia)mode)mode env d sn i b(Some y)hpy);cbn[bind ret].
      exact(equal_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fx(Nat.max fy fc))ltac:(lia)mode)env d x y v hpc).
    + destruct(CachedFramedCalls.comparison mode env r calls s2 d a b hs2 ha hb v out hr)as[ho[fc hpc]].
      split;[exact ho|exists(Nat.max fx(Nat.max fy fc))];unfold fallback.
      rewrite(ReductionRefinement.projection _ _(CoreFuelMonotonicity.all_slots fx(Nat.max fx(Nat.max fy fc))ltac:(lia)mode)mode env d sn i a(Some x)hpx);cbn[bind ret].
      rewrite(ReductionRefinement.projection _ _(CoreFuelMonotonicity.all_slots fy(Nat.max fx(Nat.max fy fc))ltac:(lia)mode)mode env d sn i b None hpy);cbn[bind ret].
      exact(equal_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fx(Nat.max fy fc))ltac:(lia)mode)env d a b v hpc).
  - destruct(CachedFramedCalls.comparison mode env r calls s1 d a b hs1 ha hb v out hr)as[ho[fc hpc]].
    split;[exact ho|exists(Nat.max fx fc)];unfold fallback.
    rewrite(ReductionRefinement.projection _ _(CoreFuelMonotonicity.all_slots fx(Nat.max fx fc)(Nat.le_max_l fx fc)mode)mode env d sn i a None hpx);cbn[bind ret].
    exact(equal_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fx fc)(Nat.le_max_r fx fc)mode)env d a b v hpc).
Qed.
Theorem loop_simulation:forall budget s d sn i a b v out,CSOK mode env s ->Frame d a ->Frame d b ->loopI mode r fe d sn i budget a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,lazyDeltaProjReduction mode(CoreKnot.pureKnot mode fuel)env d sn i budget a b=ret v.
Proof.
  induction budget as[|budget ih];intros s d sn i a b v out hs ha hb hr;[discriminate|].
  cbn[loopI]in hr;unfold bindC in hr;apply bind_ok in hr as[[q post][hq hr]];cbn[fst snd]in hr.
  destruct(CachedDeltaStep.simulation mode env fe r lookup calls scopes s d a b q post hs ha hb hq)as[hp[hfq[fq hpq]]].
  destruct q as[a' b'| | |].
  - destruct hfq as[hfa hfb];destruct(ih post d sn i a' b' v out hp hfa hfb hr)as[ho[fr hpr]].
    split;[exact ho|exists(Nat.max fq fr)];cbn[lazyDeltaProjReduction].
    rewrite(EqualityRefinement.delta_step _ _(CoreFuelMonotonicity.all_slots fq(Nat.max fq fr)(Nat.le_max_l fq fr)mode)mode env d a b(Cont a' b')hpq);cbn[bind ret].
    exact(EqualityRefinement.delta_projection _ _(CoreFuelMonotonicity.all_slots fr(Nat.max fq fr)(Nat.le_max_r fq fr)mode)budget mode env d sn i a' b' v hpr).
  - inversion hr;subst;split;[exact hp|exists fq];cbn[lazyDeltaProjReduction];rewrite hpq;reflexivity.
  - destruct(fallback_simulation post d sn i a b v out hp ha hb hr)as[ho[fr hpr]].
    split;[exact ho|exists(Nat.max fq fr)];cbn[lazyDeltaProjReduction].
    rewrite(EqualityRefinement.delta_step _ _(CoreFuelMonotonicity.all_slots fq(Nat.max fq fr)(Nat.le_max_l fq fr)mode)mode env d a b Diff hpq);cbn[bind ret].
    exact(fallback_refines _ _(CoreFuelMonotonicity.all_slots fr(Nat.max fq fr)(Nat.le_max_r fq fr)mode)mode env d sn i a b v hpr).
  - destruct(fallback_simulation post d sn i a b v out hp ha hb hr)as[ho[fr hpr]].
    split;[exact ho|exists(Nat.max fq fr)];cbn[lazyDeltaProjReduction].
    rewrite(EqualityRefinement.delta_step _ _(CoreFuelMonotonicity.all_slots fq(Nat.max fq fr)(Nat.le_max_l fq fr)mode)mode env d a b Unknown hpq);cbn[bind ret].
    exact(fallback_refines _ _(CoreFuelMonotonicity.all_slots fr(Nat.max fq fr)(Nat.le_max_r fq fr)mode)mode env d sn i a b v hpr).
Qed.
Theorem pair_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->pairI mode r fe d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,defeqProjPair mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold pairI in hr;unfold defeqProjPair.
  destruct a;destruct b;try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  destruct(Name_eqb n n1&&(n0=?n2));[|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  eapply loop_simulation;[exact hs|exact ha|exact hb|exact hr].
Qed.
End Simulation.
End CachedLazyProjection.
Print Assumptions CachedLazyProjection.pair_simulation.
