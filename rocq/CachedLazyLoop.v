(** Complete actual cached lazy equality loop. A local step factors the
    source's offset/native/delta branches; the source loop is proved equal
    to that factorization, then arbitrary self-tail budgets are simulated. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreNative CoreReduction CoreDefEq CoreKnot
  ResultRefinement EqualityRefinement CoreFuelMonotonicity SourceFrame SourceScopes CachedState CachedInvariant
  CachedCoreCalls CachedFramedCalls CachedEqualityBasics CachedDeltaBranches CachedDeltaStep CachedLazyNative
  CachedProofIrrelevance CachedStructureCertificates.
Unset Implicit Arguments.
Module CachedLazyLoop.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement CoreDefEq.
Definition foldGuard mode a b:=eager mode||(negb(hasFvar a)&&negb(hasFvar b)).
Definition stepI mode r fe d a b:CheckCM DeltaStep:=
  bindC(CachedEqualityBasics.defeqOffsetI r d a b)(fun off=>match off with
  |Some v=>retC(CachedLazyNative.verdict v)
  |None=>CachedLazyNative.runI r fe d(foldGuard mode a b)a b(CachedDeltaStep.stepI mode r fe d a b)end).
Definition step mode r env d a b:Result DeltaStep:=off<-defeqOffset r env d a b;;match off with
  |Some v=>ret(CachedLazyNative.verdict v)
  |None=>CachedLazyNative.run r env d(foldGuard mode a b)a b(lazyDeltaStep mode r env d a b)end.
Definition finish(next:Expr->Expr->Result LazyRes)a b q:=match q with
  |Cont a' b'=>next a' b'|Eq=>ret(Verdict true)|Diff=>ret(Verdict false)|Unknown=>ret(Stuck a b)end.
Definition finishI(next:Expr->Expr->CheckCM LazyRes)a b q:=match q with
  |Cont a' b'=>next a' b'|Eq=>retC(Verdict true)|Diff=>retC(Verdict false)|Unknown=>retC(Stuck a b)end.
Fixpoint loopI mode r fe d budget a b:CheckCM LazyRes:=match budget with
  |0=>fun _=>fail Internal CoreWhnfLoopFuel
  |S n=>bindC(stepI mode r fe d a b)(finishI(loopI mode r fe d n)a b)end.
Definition Framed d v:=match v with Verdict _=>True|Stuck a b=>Frame d a /\Frame d b end.
Lemma step_refines:forall p q,CallsRefine p q ->forall mode env d a b,
  Refines(step mode p env d a b)(step mode q env d a b).
Proof.
  intros;unfold step;apply bind_refines;[apply EqualityRefinement.offset;assumption|intro x;destruct x;[apply reflexive|]].
  apply CachedLazyNative.refines;[assumption|apply EqualityRefinement.delta_step;assumption].
Qed.
Lemma reference:forall mode r env d n a b,
  bind(step mode r env d a b)(finish(lazyDeltaReduction mode r env d n)a b)=
  lazyDeltaReduction mode r env d(S n)a b.
Proof.
  intros;unfold step;cbn[lazyDeltaReduction];rewrite CachedProofIrrelevance.bind_assoc.
  apply CachedStructureCertificates.bind_congr;intro off;destruct off as[v|].
  - destruct v;reflexivity.
  - unfold CachedLazyNative.run,foldGuard;rewrite CachedProofIrrelevance.bind_assoc.
    apply CachedStructureCertificates.bind_congr;intro an;destruct an.
    + rewrite CachedProofIrrelevance.bind_assoc;apply CachedStructureCertificates.bind_congr;intro v;destruct v;reflexivity.
    + rewrite CachedProofIrrelevance.bind_assoc;apply CachedStructureCertificates.bind_congr;intro bn;destruct bn.
      * rewrite CachedProofIrrelevance.bind_assoc;apply CachedStructureCertificates.bind_congr;intro v;destruct v;reflexivity.
      * reflexivity.
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Hypothesis scopes:SourceScopes.Scoped env.
Lemma step_simulation:forall s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->stepI mode r fe d a b s=ret(v,out) ->
  CSOK mode env out /\CachedDeltaBranches.Framed d v /\exists fuel,step mode(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros s d a b v out hs ha hb hr;unfold stepI,bindC in hr;apply bind_ok in hr as[[off post][hc hr]];cbn[fst snd]in hr.
  destruct(CachedEqualityBasics.offset mode env r calls s d a b off post hs ha hb hc)as[hp[fc hpc]];destruct off as[answer|].
  - inversion hr;subst;split;[exact hp|split;[destruct answer;exact I|exists fc;unfold step;rewrite hpc;reflexivity]].
  - assert(hnext:forall s v out,CSOK mode env s ->CachedDeltaStep.stepI mode r fe d a b s=ret(v,out) ->
      CSOK mode env out /\CachedDeltaBranches.Framed d v /\exists fuel,lazyDeltaStep mode(CoreKnot.pureKnot mode fuel)env d a b=ret v).
    { intros;eapply CachedDeltaStep.simulation;[exact lookup|exact calls|exact scopes|exact H|exact ha|exact hb|exact H0]. }
    destruct(CachedLazyNative.simulation mode env fe r lookup calls d(foldGuard mode a b)a b
      (CachedDeltaStep.stepI mode r fe d a b)(fun f=>lazyDeltaStep mode(CoreKnot.pureKnot mode f)env d a b)
      ltac:(intros;apply EqualityRefinement.delta_step;apply CoreFuelMonotonicity.all_slots;assumption)
      hnext post v out hp ha hb hr)as[ho[hfv[fn hpn]]].
    split;[exact ho|split;[exact hfv|exists(Nat.max fc fn)]].
    unfold step;rewrite(EqualityRefinement.offset _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc fn)(Nat.le_max_l fc fn)mode)env d a b None hpc);cbn[bind ret].
    eapply CachedLazyNative.refines;[apply CoreFuelMonotonicity.all_slots;apply Nat.le_max_r| |exact hpn].
    apply EqualityRefinement.delta_step;apply CoreFuelMonotonicity.all_slots;apply Nat.le_max_r.
Qed.
Theorem simulation:forall budget s d a b v out,CSOK mode env s ->Frame d a ->Frame d b ->loopI mode r fe d budget a b s=ret(v,out) ->
  CSOK mode env out /\Framed d v /\exists fuel,lazyDeltaReduction mode(CoreKnot.pureKnot mode fuel)env d budget a b=ret v.
Proof.
  induction budget as[|budget ih];intros s d a b v out hs ha hb hr;[discriminate|].
  cbn[loopI]in hr;unfold bindC in hr;apply bind_ok in hr as[[q post][hq hr]];cbn[fst snd]in hr.
  destruct(step_simulation s d a b q post hs ha hb hq)as[hp[hfq[fq hpq]]];destruct q as[a' b'| | |].
  - destruct hfq as[hfa hfb];destruct(ih post d a' b' v out hp hfa hfb hr)as[ho[hfv[fr hpr]]].
    split;[exact ho|split;[exact hfv|exists(Nat.max fq fr)]];rewrite <-reference.
    rewrite(step_refines _ _(CoreFuelMonotonicity.all_slots fq(Nat.max fq fr)(Nat.le_max_l fq fr)mode)mode env d a b(Cont a' b')hpq);cbn[bind ret finish].
    exact(EqualityRefinement.delta_loop _ _(CoreFuelMonotonicity.all_slots fr(Nat.max fq fr)(Nat.le_max_r fq fr)mode)budget mode env d a' b' v hpr).
  - inversion hr;subst;split;[exact hp|split;[exact I|exists fq;rewrite <-reference,hpq;reflexivity]].
  - inversion hr;subst;split;[exact hp|split;[exact I|exists fq;rewrite <-reference,hpq;reflexivity]].
  - inversion hr;subst;split;[exact hp|split;[split;assumption|exists fq;rewrite <-reference,hpq;reflexivity]].
Qed.
End Simulation.
End CachedLazyLoop.
Print Assumptions CachedLazyLoop.reference.
Print Assumptions CachedLazyLoop.simulation.
