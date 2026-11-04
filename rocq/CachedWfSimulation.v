(** Successful shared-state WF queries, including false candidate results,
    reproduce the actual pure checks at a constructed common finite fuel. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement
  SourceFrame SourceIndex NatOperationChecks NatWfChecks CachedState CachedInvariant CachedCoreCalls CachedFramedCalls
  CachedDeclarationChecks CachedWfPins CachedWfChecks CachedWfFrames CachedWfMonotonicity.
Import ListNotations.
Unset Implicit Arguments.
Module CachedWfSimulation.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement NatOperationChecks NatWfChecks.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem types:forall pins s b out,CSOK mode env s->
  Forall(fun p=>Frame 0(typePinStored env(fst p))/\Frame 0(snd p))pins->
  CachedWfChecks.types r fe pins s=ret(b,out)->CSOK mode env out/\exists fuel,
    checkTypePins(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env pins=ret b.
Proof.
  induction pins as[|[n ty]rest ih];intros s b out hs hf hr.
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
  - inversion hf as[|x xs hab hrest];subst;destruct hab as[ha hb];cbn[fst snd]in ha,hb.
    cbn[CachedWfChecks.types]in hr;apply bind_run in hr as[ok[post[he hr]]].
    rewrite(CachedWfPins.type_reference fe env lookup)in he.
    destruct(CachedFramedCalls.comparison mode env r calls s 0(typePinStored env n)ty hs ha hb ok post he)as[hp[f hfe]].
    destruct ok.
    + destruct(ih post b out hp hrest hr)as[ho[g hge]];split;[exact ho|exists(Nat.max f g)].
      cbn[checkTypePins CoreReduction.checkerOps opDefEq].
      rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots f(Nat.max f g)(Nat.le_max_l f g)mode)env 0(typePinStored env n)ty true hfe).
      cbn[bind ret];exact(CachedWfMonotonicity.types mode g(Nat.max f g)(Nat.le_max_r f g)env rest b hge).
    + inversion hr;subst;split;[exact hp|exists f];cbn[checkTypePins CoreReduction.checkerOps opDefEq];rewrite hfe;reflexivity.
Qed.
Theorem certificates:forall c value stmts proofs s b out,CSOK mode env s->Forall(CachedWfFrames.Inputs c value)stmts->
  CachedWfChecks.certificates r fe c value stmts proofs s=ret(b,out)->CSOK mode env out/\exists fuel,
    checkDivModCerts(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env c value stmts proofs=ret b.
Proof.
  intros c value stmts;induction stmts as[|[hyps eqE]rest ih];intros[|proof proofs]s b out hs hf hr;
    try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  inversion hf as[|x xs hframe hrest];subst;cbn[CachedWfChecks.certificates]in hr.
  rewrite(CachedWfPins.cert_reference fe env lookup)in hr.
  destruct(divModCertGuard env c value hyps eqE proof)eqn:hg.
  - destruct(hframe env proof hg)as[ha ht];cbn[fst snd]in ha,ht.
    apply bind_run in hr as[tp[post[hi hr]]];apply bind_run in hr as[ok[post'[he hr]]].
    destruct(CachedFramedCalls.inference mode env r calls s 4 _ hs ha tp post hi)as[hp[htp[fi hfi]]].
    destruct(CachedFramedCalls.comparison mode env r calls post 4 tp _ hp htp ht ok post' he)as[hp'[feq hfe]].
    set(fq:=Nat.max fi feq).
    pose proof(full_refines _ _(CoreFuelMonotonicity.all_slots fi fq(Nat.le_max_l fi feq)mode)env 4 _ tp hfi)as hqi.
    pose proof(equal_refines _ _(CoreFuelMonotonicity.all_slots feq fq(Nat.le_max_r fi feq)mode)env 4 tp _ ok hfe)as hqe.
    destruct ok.
    + destruct(ih proofs post' b out hp' hrest hr)as[ho[fr hfr]];split;[exact ho|exists(Nat.max fq fr)].
      cbn[checkDivModCerts];rewrite hg;cbn[CoreReduction.checkerOps opInfer opDefEq].
      rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots fq(Nat.max fq fr)(Nat.le_max_l fq fr)mode)env 4 _ tp hqi);cbn[bind ret].
      rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots fq(Nat.max fq fr)(Nat.le_max_l fq fr)mode)env 4 tp _ true hqe);cbn[bind ret].
      exact(CachedWfMonotonicity.certificates mode fr(Nat.max fq fr)(Nat.le_max_r fq fr)env c value rest proofs b hfr).
    + inversion hr;subst;split;[exact hp'|exists fq];cbn[checkDivModCerts];rewrite hg;cbn[CoreReduction.checkerOps opInfer opDefEq].
      rewrite hqi;cbn[bind ret];rewrite hqe;reflexivity.
  - inversion hr;subst;split;[exact hs|exists 0];cbn[checkDivModCerts];rewrite hg;reflexivity.
Qed.
End Simulation.
End CachedWfSimulation.
Print Assumptions CachedWfSimulation.types.
Print Assumptions CachedWfSimulation.certificates.
