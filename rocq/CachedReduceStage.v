(** Immediate reduce* opaque installation pushes last. The value check and
    identity certificate share the old-environment cache; only shape
    inspection sees the read-only overlay. Ordinary opaques remain the
    separable driver's responsibility, as in ParsedC.lean. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot SourceFrame SourceIndex SourceIndexOverlay
  SourceValues SourceTrustStage CachedState CachedInvariant CachedCoreCalls CachedFramedCalls
  CachedDeclarationChecks CachedCheckedValues CachedIndexedValues CachedReduceCertificate.
Import ListNotations.
Unset Implicit Arguments.
Module CachedReduceStage.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks.
Module T:=SourceTrustStage.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Definition check r fe cv value:CheckCM SourceIndex.Indexed:=
  bindC(CachedIndexedValues.constant r fe cv)(fun _=>
  bindC(lift(guard(Name_mem(cv_name cv)T.reduceOpNames)Internal CoreReductionUnsupported))(fun _=>
  bindC(CachedIndexedValues.value r fe cv value)(fun _=>
  bindC(CachedReduceCertificate.check r fe(SourceIndex.overlay fe[CIAxiom cv])(cv_name cv)value)(fun _=>
    retC(SourceIndex.push fe(CIAxiom cv)))))).
Theorem ordinary_declines:forall r fe cv value s post,
  CachedIndexedValues.constant r fe cv s=ret(tt,post)->Name_mem(cv_name cv)T.reduceOpNames=false->
  check r fe cv value s=fail Internal CoreReductionUnsupported.
Proof. intros;unfold check,bindC;rewrite H;cbn[bind ret fst snd];unfold lift;rewrite H0;reflexivity. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem success:forall s cv value fe out,CSOK mode env s->check r(SourceIndex.make env)cv value s=ret(fe,out)->
  CSOK mode env out /\fe=SourceIndex.push(SourceIndex.make env)(CIAxiom cv) /\
  exists fuel,T.opaque(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env cv value=
    ret(mkEnv(CIAxiom cv::env_consts env)(env_tables env)).
Proof.
  intros s cv value fe out hs hr;unfold check in hr.
  apply bind_run in hr as[[][s1[hc hr]]].
  apply bind_run in hr as[[][s2[hg hr]]];apply lift_run in hg as[hg h2];subst s2.
  apply guard_ok in hg as[hn _].
  apply bind_run in hr as[[][s2[hv hr]]];apply bind_run in hr as[[][s3[hp hr]]].
  inversion hr;subst fe s3.
  assert(hpair:CachedCheckedValues.check r env cv value s=ret(tt,s2)).
  { rewrite <-(CachedIndexedValues.check_reference _ env(SourceIndex.make_find env));
      unfold CachedIndexedValues.check,bindC;rewrite hc;exact hv. }
  destruct(CachedCheckedValues.pair mode env r calls s cv value s2 hs hpair)as[h2[fv[htype hvalue]]].
  assert(hframe:Frame 0 value).
  { unfold CachedIndexedValues.value in hv;apply bind_run in hv as[[][s3[hguard rest]]].
    apply lift_run in hguard as[hguard h3];rewrite(CachedIndexedValues.guards_reference _ env(SourceIndex.make_find env))in hguard.
    exact(CachedCheckedValues.value_frame env cv value hguard). }
  destruct(CachedReduceCertificate.success mode env(mkEnv(CIAxiom cv::env_consts env)(env_tables env))
    (SourceIndex.make env)(SourceIndex.overlay(SourceIndex.make env)[CIAxiom cv])r
    (SourceIndex.make_find env)(SourceIndexOverlay.find env[CIAxiom cv])calls s2(cv_name cv)value out h2 hframe hp)
    as[ho[fp hpin]].
  split;[exact ho|split;[reflexivity|exists(Nat.max fv fp)]].
  unfold T.opaque;rewrite(CachedCheckedValues.constant_monotone mode fv(Nat.max fv fp)(Nat.le_max_l fv fp)env cv tt htype).
  cbn[bind ret];unfold SourceValues.checkOpaqueVal.
  rewrite(CachedCheckedValues.value_monotone mode fv(Nat.max fv fp)(Nat.le_max_l fv fp)env cv value tt hvalue).
  cbn[bind ret];rewrite hn.
  rewrite(CachedReduceCertificate.monotone mode fp(Nat.max fv fp)(Nat.le_max_r fv fp)env
    (mkEnv(CIAxiom cv::env_consts env)(env_tables env))(cv_name cv)value tt hpin);reflexivity.
Qed.
End Simulation.
End CachedReduceStage.
Print Assumptions CachedReduceStage.success.
