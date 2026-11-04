(** Complete immediate native-definition arm of ParsedC.lean: header,
    native-name gate, unpushed checked value, structural equations and WF
    variants against the old index/post overlay, followed by the sole push. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax EnvExtend BlockInstall CoreNative CoreReduction CoreKnot SourceFrame SourceScopes SourceConstants
  SourceIndex SourceIndexOverlay SourceValues NatOperationInstall NatDefinitionStage NatWfChecks
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks CachedCheckedValues CachedIndexedValues
  CachedNatEquations CachedWfChecks CachedWfMonotonicity CachedWfVariants.
Import ListNotations.
Unset Implicit Arguments.
Module CachedNatDefinitionStage.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Definition check r pins fe cv value hint:CheckCM SourceIndex.Indexed:=
  bindC(CachedIndexedValues.constant r fe cv)(fun _=>
  bindC(lift(guard(Name_mem(cv_name cv)CoreNative.natOpNames ||Name_mem(cv_name cv)CoreNative.natDivModNames)Internal NativeNatUnsupported))(fun _=>
  bindC(CachedIndexedValues.value r fe cv value)(fun _=>
    let ci:=CIDefn cv value hint in let after:=SourceIndex.overlay fe[ci]in
    bindC(CachedNatEquations.structural r fe after(cv_name cv))(fun _=>
    bindC(if Name_mem(cv_name cv)CoreNative.natDivModNames then CachedWfChecks.check r pins fe after(cv_name cv)else retC tt)(fun _=>
      retC(SourceIndex.push fe ci)))))).
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Hypothesis scopes:SourceScopes.Scoped env.
Theorem success:forall pins s cv value hint fe out,CSOK mode env s->
  check r pins(SourceIndex.make env)cv value hint s=ret(fe,out)->
  CSOK mode env out/\fe=SourceIndex.push(SourceIndex.make env)(CIDefn cv value hint)/\exists fuel,
    NatDefinitionStage.check(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins env cv value hint=
      ret(mkEnv(CIDefn cv value hint::env_consts env)(env_tables env)).
Proof.
  intros pins s cv value hint fe out hs hr;unfold check in hr.
  apply bind_run in hr as[[][s1[hc hr]]];apply bind_run in hr as[[][s2[hg hr]]].
  apply lift_run in hg as[hg h2];subst s2.
  apply bind_run in hr as[[][s2[hv hr]]];apply bind_run in hr as[[][s3[hstr hr]]].
  apply bind_run in hr as[[][s4[hwf hr]]];inversion hr;subst fe s4.
  assert(hpair:CachedCheckedValues.check r env cv value s=ret(tt,s2)).
  { rewrite <-(CachedIndexedValues.check_reference _ env(SourceIndex.make_find env));
      unfold CachedIndexedValues.check,bindC;rewrite hc;exact hv. }
  destruct(CachedCheckedValues.pair mode env r calls s cv value s2 hs hpair)as[h2[fv[htype hvalue]]].
  assert(hframe:Frame 0 value).
  { destruct(SourceValues.value_scope _ env cv value hvalue)as[_[hf hb]];apply SourceConstants.closed_frame;assumption. }
  set(env2:=mkEnv(CIDefn cv value hint::env_consts env)(env_tables env)).
  set(after:=SourceIndex.overlay(SourceIndex.make env)[CIDefn cv value hint]).
  assert(lookup2:forall n,SourceIndex.find after n=Env_find env2 n)by(intro;apply SourceIndexOverlay.find).
  assert(own:SourceIndex.find after(cv_name cv)=Some(CIDefn cv value hint)).
  { rewrite lookup2;apply Env_find_prepend_same. }
  assert(values:forall cv' v hint',SourceIndex.find after(cv_name cv)=Some(CIDefn cv' v hint')->Frame 0 v).
  { intros cv' v hint' h;rewrite own in h;inversion h;subst v;exact hframe. }
  destruct(CachedNatEquations.structural_success mode env r calls(SourceIndex.make env)after env2(cv_name cv)s2 s3
    lookup2 values h2 hstr)as[h3[fs hfs]].
  assert(wf:CSOK mode env out/\exists fw,
    (if Name_mem(cv_name cv)CoreNative.natOpWfNames then
      NatWfChecks.checkDivModPin(CoreReduction.checkerOps(CoreKnot.pureKnot mode fw))pins env env2(cv_name cv)else ret tt)=ret tt).
  { destruct(Name_mem(cv_name cv)CoreNative.natDivModNames)eqn:hn.
    - destruct(CachedWfVariants.check mode env(SourceIndex.make env)r(SourceIndex.make_find env)calls scopes
        pins after env2(cv_name cv)s3 out lookup2 values hn h3 hwf)as[ho[f hf]].
      split;[exact ho|exists f];change(Name_mem(cv_name cv)CoreNative.natOpWfNames=true)in hn;rewrite hn;exact hf.
    - inversion hwf;subst out;split;[exact h3|exists 0];change(Name_mem(cv_name cv)CoreNative.natOpWfNames=false)in hn;rewrite hn;reflexivity. }
  destruct wf as[ho[fw hfw]];split;[exact ho|split;[reflexivity|]].
  set(f:=Nat.max fv(Nat.max fs fw));exists f.
  assert(hfv:fv<=f)by apply Nat.le_max_l.
  assert(hsf:fs<=f)by(exact(Nat.le_trans _ _ _(Nat.le_max_l fs fw)(Nat.le_max_r fv(Nat.max fs fw)))).
  assert(hwf':fw<=f)by(exact(Nat.le_trans _ _ _(Nat.le_max_r fs fw)(Nat.le_max_r fv(Nat.max fs fw)))).
  pose proof(CachedCheckedValues.constant_monotone mode fv f hfv env cv tt htype)as ht'.
  pose proof(CachedCheckedValues.value_monotone mode fv f hfv env cv value tt hvalue)as hv'.
  pose proof(CachedNatEquations.structural_monotone mode fs f hsf env env2(cv_name cv)tt hfs)as hs'.
  assert(hw':(if Name_mem(cv_name cv)CoreNative.natOpWfNames then
    NatWfChecks.checkDivModPin(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))pins env env2(cv_name cv)else ret tt)=ret tt).
  { destruct(Name_mem(cv_name cv)CoreNative.natOpWfNames);[exact(CachedWfMonotonicity.check mode fw f hwf' pins env env2(cv_name cv)tt hfw)|reflexivity]. }
  unfold env2 in hs',hw'.
  unfold NatDefinitionStage.check,NatOperationInstall.definitionStage;rewrite ht';cbn[bind ret].
  unfold SourceValues.checkDefnVal;rewrite hv';cbn[bind ret];rewrite hs';cbn[bind ret];rewrite hw';reflexivity.
Qed.
End Simulation.
End CachedNatDefinitionStage.
Print Assumptions CachedNatDefinitionStage.success.
