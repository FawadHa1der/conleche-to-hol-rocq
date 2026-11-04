(** Actual cached constructor checking: header, reverse parameter
    comparisons and field sorts share state and replay at one finite pure
    fuel. Every comparison/inference frame comes from the checked header
    and the actual canonical telescope openings. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall CoreReduction CoreKnot SourceIndex
  SourceFrame CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks CachedCheckedValues
  CachedBlockInstall CachedBlockQueries CachedDomainSimulation CachedFieldFrames CachedFieldSortSimulation CachedGuardLists.
Import ListNotations.
Unset Implicit Arguments.
Module CachedConstructorSimulation.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks.
Module K:=CachedBlockInstall.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Simulation.
Variables(mode:CheckMode)(env0 env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem constructor:forall s t lps np ni u prop large cv nf former stored sorts out,
  CSOK mode env s->Frame 0(cv_type former)->
  K.checkSumCtor(CachedBlockQueries.operations r)(SourceIndex.make env0)(SourceIndex.make env)
    t lps np ni u prop large cv nf former s=ret((stored,sorts),out)->
  stored=cv/\CSOK mode env out/\exists fuel,
    checkSumCtor(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env0 env
      t lps np ni u prop large cv nf former=ret(cv,sorts).
Proof.
  intros s t lps np ni u prop large cv nf former stored sorts out hs hformer hr;unfold K.checkSumCtor in hr.
  apply bind_run in hr as[[][post[hc hr]]].
  apply bind_run in hr as[[rawFields rawReturn][next[hb hr]]];apply lift_run in hb as[hb he];subst next;apply unwrap_ok in hb.
  apply bind_run in hr as[[][next[hraw hr]]];apply lift_run in hraw as[hraw he];subst next;apply guard_ok in hraw as[hraw _].
  apply bind_run in hr as[[ps body][next[hp hr]]];apply lift_run in hp as[hp he];subst next;apply unwrap_ok in hp.
  apply bind_run in hr as[[qs fbody][next[hq hr]]];apply lift_run in hq as[hq he];subst next;apply unwrap_ok in hq.
  apply bind_run in hr as[[][post'[hd hr]]].
  apply bind_run in hr as[[fvs residue][next[hx hr]]];apply lift_run in hx as[hx he];subst next;apply unwrap_ok in hx.
  apply bind_run in hr as[[][next[hres hr]]];apply lift_run in hres as[hres he];subst next;apply guard_ok in hres as[hres _].
  apply bind_run in hr as[[][next[hfields hr]]];apply lift_run in hfields as[hfields he];subst next;apply guard_ok in hfields as[hfields _].
  apply bind_run in hr as[[][next[hindices hr]]];apply lift_run in hindices as[hindices he];subst next;apply guard_ok in hindices as[hindices _].
  apply bind_run in hr as[us[final[hsorts hr]]];inversion hr;subst stored sorts out;split;[reflexivity|].
  cbn[fst snd]in hb,hraw,hp,hq,hd,hx,hres,hfields,hindices,hsorts.
  rewrite CachedBlockQueries.pure_environment in hc.
  destruct(CachedCheckedValues.constant mode env r calls s cv post hs hc)as[hpost[hcv[fc hfc]]].
  destruct(CachedDomainSimulation.domains mode env r calls np Unsupported 0 ps(map fvarTypeD qs)post post' hpost
    (CachedDomainSimulation.canonical ps qs(CachedDomainSimulation.opened np(cv_type cv)ps body hcv hp)
      (CachedDomainSimulation.opened np(cv_type former)qs fbody hformer hq))hd)as[hpost'[fd hfd]].
  pose proof(proj2(CachedFieldFrames.opened np 0(cv_type cv)ps body hcv hp))as hbody;cbn[Nat.add]in hbody.
  pose proof(proj1(CachedFieldFrames.opened nf np body fvs residue hbody hx))as hframes.
  destruct(CachedFieldSortSimulation.fields mode env r calls nf post' prop large u np fvs(skipn np(getAppArgs residue))us final hpost' hframes hsorts)as[ho[ff hff]].
  split;[exact ho|exists(Nat.max fc(Nat.max fd ff))];unfold checkSumCtor.
  rewrite(CachedCheckedValues.constant_monotone mode fc(Nat.max fc(Nat.max fd ff))ltac:(lia)env cv tt hfc);cbn[bind ret].
  rewrite hb;cbn[unwrap bind ret fst snd];rewrite hraw;cbn[guard bind ret].
  rewrite hp,hq;cbn[unwrap bind ret fst snd].
  unfold checkStructDomsAt;rewrite(CachedDomainSimulation.monotone mode fd(Nat.max fc(Nat.max fd ff))ltac:(lia)env Unsupported 0 ps(map fvarTypeD qs)np tt hfd);cbn[bind ret].
  rewrite hx;cbn[unwrap bind ret fst snd];rewrite hres;cbn[guard bind ret].
  rewrite(CachedGuardLists.annotations _ env0(SourceIndex.make_find env0))in hfields.
  rewrite(CachedGuardLists.expressions _ env0(SourceIndex.make_find env0))in hindices.
  rewrite hfields,hindices;cbn[guard bind ret].
  rewrite(CachedFieldSortSimulation.monotone mode ff(Nat.max fc(Nat.max fd ff))ltac:(lia)env prop large u np fvs(skipn np(getAppArgs residue))nf us hff);reflexivity.
Qed.
End Simulation.
End CachedConstructorSimulation.
Print Assumptions CachedConstructorSimulation.constructor.
