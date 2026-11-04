(** Full cached preparation in source order: K rescue of the raw major with
    no following normalization; otherwise raw structure rescue, then whnf,
    literal conversion and one final rescue only on its constructor miss. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall SourceIndex IotaExecution MajorPreparation CoreLiterals
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement MajorRefinement SourceFrame
  CachedState CachedInvariant CachedCoreCalls CachedGuards CachedFramedCalls
  CachedLiteralReduction CachedMajorConversion.
Import ListNotations.
Unset Implicit Arguments.
Module CachedMajorPreparation.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement.
Definition fallbackI mode r fe d recName rules major:CheckCM Expr:=
  bindC(CachedCoreCalls.whnf r d major)(fun m0=>
  bindC(CachedLiteralReduction.litMajorToCtorI r fe d m0)(fun m1=>
    CachedMajorConversion.majorToCtorI mode r fe d recName rules m1)).
Definition fallback mode r env d recName rules major:Result Expr:=
  m0<-CoreReduction.whnf r env d major;;
  m1<-CoreLiterals.litMajorToCtor(CoreReduction.checkerOps r)env d m0;;
  MajorPreparation.majorToCtor mode(CoreReduction.majorCalls r)env d recName rules m1.
Definition prepareMajorI mode r fe d recName rules major:CheckCM Expr:=
  if IotaExecution.recRuleK rules then
    bindC(CachedMajorConversion.majorToCtorI mode r fe d recName rules major)(fun mk=>
      if CachedGuards.isCtorAppC fe mk then CachedLiteralReduction.litMajorToCtorI r fe d mk else retC mk)
  else bindC(if CoreLiterals.isStrLit major then retC major
    else CachedMajorConversion.majorToCtorI mode r fe d recName rules major)(fun me=>
      if CachedGuards.isCtorAppC fe me then retC me else fallbackI mode r fe d recName rules me).
Lemma fallback_refines:forall p q,CallsRefine p q ->forall mode env d c rules e,
  Refines(fallback mode p env d c rules e)(fallback mode q env d c rules e).
Proof.
  intros;unfold fallback;apply bind_refines;[eapply normal_refines;exact H|intro].
  apply bind_refines;[apply MajorRefinement.literal;apply checker_refines;exact H|intro].
  apply MajorRefinement.major_to_ctor;apply MajorRefinement.major_calls;exact H.
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis projections:forall n i,SourceIndex.findProj fe n i=Env_findProj env n i.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Lemma fallback_simulation:forall s d c rules e v out,CSOK mode env s ->Frame d e ->
  fallbackI mode r fe d c rules e s=ret(v,out) ->CSOK mode env out /\Frame d v /\exists fuel,
  fallback mode(CoreKnot.pureKnot mode fuel)env d c rules e=ret v.
Proof.
  intros s d c rules e v out hs he hr;unfold fallbackI,bindC in hr.
  apply bind_ok in hr as[[m0 s0][h0 hr]];cbn[fst snd]in hr.
  destruct(CachedFramedCalls.normal mode env r calls s d e hs he m0 s0 h0)as[hs0[hf0[f0 hp0]]].
  apply bind_ok in hr as[[m1 s1][h1 hr]];cbn[fst snd]in hr.
  destruct(CachedLiteralReduction.major_simulation mode env fe r lookup calls s0 d m0 m1 s1 hs0 hf0 h1)as[hs1[hf1[f1 hp1]]].
  destruct(CachedMajorConversion.simulation mode env fe r lookup projections calls s1 d c rules m1 v out hs1 hf1 hr)as[ho[hfv[f2 hp2]]].
  split;[exact ho|split;[exact hfv|exists(Nat.max f0(Nat.max f1 f2))]];unfold fallback.
  rewrite(normal_refines _ _(CoreFuelMonotonicity.all_slots f0(Nat.max f0(Nat.max f1 f2))ltac:(lia)mode)env d e m0 hp0);cbn[bind ret].
  rewrite(MajorRefinement.literal _ _(checker_refines _ _(CoreFuelMonotonicity.all_slots f1(Nat.max f0(Nat.max f1 f2))ltac:(lia)mode))env d m0 m1 hp1);cbn[bind ret].
  exact(MajorRefinement.major_to_ctor _ _(MajorRefinement.major_calls _ _(CoreFuelMonotonicity.all_slots f2(Nat.max f0(Nat.max f1 f2))ltac:(lia)mode))mode env d c rules m1 v hp2).
Qed.
Lemma raw_simulation:forall s d c rules e v out,CSOK mode env s ->Frame d e ->
  (if CoreLiterals.isStrLit e then retC e else CachedMajorConversion.majorToCtorI mode r fe d c rules e)s=ret(v,out) ->
  CSOK mode env out /\Frame d v /\exists fuel,
  (if CoreLiterals.isStrLit e then ret e else MajorPreparation.majorToCtor mode(CoreReduction.majorCalls(CoreKnot.pureKnot mode fuel))env d c rules e)=ret v.
Proof.
  intros;destruct(CoreLiterals.isStrLit e);[inversion H1;subst;split;[exact H|split;[exact H0|exists 0;reflexivity]]|].
  eapply CachedMajorConversion.simulation;[exact lookup|exact projections|exact calls|exact H|exact H0|exact H1].
Qed.
Lemma raw_mono:forall f F,f<=F ->forall d c rules e v,
  (if CoreLiterals.isStrLit e then ret e else MajorPreparation.majorToCtor mode(CoreReduction.majorCalls(CoreKnot.pureKnot mode f))env d c rules e)=ret v ->
  (if CoreLiterals.isStrLit e then ret e else MajorPreparation.majorToCtor mode(CoreReduction.majorCalls(CoreKnot.pureKnot mode F))env d c rules e)=ret v.
Proof.
  intros f F h d c rules e;destruct(CoreLiterals.isStrLit e);[auto|].
  apply MajorRefinement.major_to_ctor;apply MajorRefinement.major_calls;apply CoreFuelMonotonicity.all_slots;exact h.
Qed.
Theorem simulation:forall s d c rules e v out,CSOK mode env s ->Frame d e ->
  prepareMajorI mode r fe d c rules e s=ret(v,out) ->CSOK mode env out /\Frame d v /\exists fuel,
  MajorPreparation.prepareMajor mode(CoreReduction.majorCalls(CoreKnot.pureKnot mode fuel))env d c rules e=ret v.
Proof.
  intros s d c rules e v out hs he hr;unfold prepareMajorI in hr;unfold MajorPreparation.prepareMajor.
  destruct(IotaExecution.recRuleK rules).
  - unfold bindC in hr;apply bind_ok in hr as[[mk post][hk hr]];cbn[fst snd]in hr.
    destruct(CachedMajorConversion.simulation mode env fe r lookup projections calls s d c rules e mk post hs he hk)as[hp[hfm[fk hpk]]].
    rewrite(proj1(CachedGuards.heads_correspond fe env lookup mk))in hr.
    destruct(MajorPreparation.isCtorApp env mk)eqn:hc.
    + destruct(CachedLiteralReduction.major_simulation mode env fe r lookup calls post d mk v out hp hfm hr)as[ho[hfv[fl hpl]]].
      split;[exact ho|split;[exact hfv|exists(Nat.max fk fl)]].
      rewrite(MajorRefinement.major_to_ctor _ _(MajorRefinement.major_calls _ _(CoreFuelMonotonicity.all_slots fk(Nat.max fk fl)(Nat.le_max_l fk fl)mode))mode env d c rules e mk hpk);cbn[bind ret];rewrite hc.
      exact(MajorRefinement.literal _ _(checker_refines _ _(CoreFuelMonotonicity.all_slots fl(Nat.max fk fl)(Nat.le_max_r fk fl)mode))env d mk v hpl).
    + inversion hr;subst;split;[exact hp|split;[exact hfm|exists fk]].
      rewrite hpk;cbn[bind ret];rewrite hc;reflexivity.
  - unfold bindC in hr;apply bind_ok in hr as[[me post][he' hr]];cbn[fst snd]in hr.
    destruct(raw_simulation s d c rules e me post hs he he')as[hp[hfm[fe' hpe]]].
    rewrite(proj1(CachedGuards.heads_correspond fe env lookup me))in hr.
    destruct(MajorPreparation.isCtorApp env me)eqn:hc.
    + inversion hr;subst;split;[exact hp|split;[exact hfm|exists fe']].
      rewrite hpe;cbn[bind ret];rewrite hc;reflexivity.
    + destruct(fallback_simulation post d c rules me v out hp hfm hr)as[ho[hfv[ff hpf]]].
      split;[exact ho|split;[exact hfv|exists(Nat.max fe' ff)]].
      rewrite(raw_mono fe'(Nat.max fe' ff)(Nat.le_max_l fe' ff)d c rules e me hpe);cbn[bind ret];rewrite hc.
      exact(fallback_refines _ _(CoreFuelMonotonicity.all_slots ff(Nat.max fe' ff)(Nat.le_max_r fe' ff)mode)mode env d c rules me v hpf).
Qed.
End Simulation.
End CachedMajorPreparation.
Print Assumptions CachedMajorPreparation.simulation.
