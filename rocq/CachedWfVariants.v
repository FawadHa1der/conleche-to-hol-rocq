(** Shared-state WF variants and retry loop. Every attempted false result
    contributes its actual state and fuel witness to the accepted run. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreNative CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement
  SourceFrame SourceScopes SourceIndex NatWfChecks CachedState CachedInvariant CachedCoreCalls CachedFramedCalls
  CachedDeclarationChecks CachedWfPins CachedWfChecks CachedWfFrames CachedWfMonotonicity CachedWfSimulation.
Import ListNotations.
Unset Implicit Arguments.
Module CachedWfVariants.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement NatWfChecks.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Hypothesis scopes:SourceScopes.Scoped env.
Theorem variant:forall c value ps s b out,Name_mem c CoreNative.natOpWfNames=true->Frame 0 value->
  divModPinGuard ps env c=true->CSOK mode env s->CachedWfChecks.variant r fe c value ps s=ret(b,out)->
  CSOK mode env out/\exists fuel,checkDivModPinAt(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env c value ps=ret b.
Proof.
  intros c value ps s b out hn hv hg hs hr.
  destruct(CachedWfFrames.pin ps env c scopes hg)as[hpin htypes].
  unfold CachedWfChecks.variant in hr;apply bind_run in hr as[ok[post[ht hr]]].
  destruct(CachedWfSimulation.types mode env fe r lookup calls _ s ok post hs htypes ht)as[hp[ft hft]].
  destruct ok.
  - apply bind_run in hr as[ok[post'[he hr]]].
    destruct(CachedFramedCalls.comparison mode env r calls post 0 value(divModDeclPin ps c)hp hv hpin ok post' he)as[hp'[feq hfe]].
    set(fq:=Nat.max ft feq).
    pose proof(CachedWfMonotonicity.types mode ft fq(Nat.le_max_l ft feq)env _ true hft)as hqt.
    pose proof(equal_refines _ _(CoreFuelMonotonicity.all_slots feq fq(Nat.le_max_r ft feq)mode)env 0 value(divModDeclPin ps c)ok hfe)as hqe.
    destruct ok.
    + destruct(CachedWfSimulation.certificates mode env fe r lookup calls c value _ _ post' b out hp'
        (CachedWfFrames.statements c value hn hv)hr)as[ho[fc hfc]].
      split;[exact ho|exists(Nat.max fq fc)];unfold checkDivModPinAt.
      rewrite(CachedWfMonotonicity.types mode fq(Nat.max fq fc)(Nat.le_max_l fq fc)env _ true hqt);cbn[bind ret CoreReduction.checkerOps opDefEq].
      rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots fq(Nat.max fq fc)(Nat.le_max_l fq fc)mode)env 0 value(divModDeclPin ps c)true hqe);cbn[bind ret].
      exact(CachedWfMonotonicity.certificates mode fc(Nat.max fq fc)(Nat.le_max_r fq fc)env c value _ _ b hfc).
    + inversion hr;subst;split;[exact hp'|exists fq];unfold checkDivModPinAt;rewrite hqt;cbn[bind ret CoreReduction.checkerOps opDefEq];rewrite hqe;reflexivity.
  - inversion hr;subst;split;[exact hp|exists ft];unfold checkDivModPinAt;rewrite hft;reflexivity.
Qed.
Theorem loop:forall pins c value s out,Name_mem c CoreNative.natOpWfNames=true->Frame 0 value->CSOK mode env s->
  CachedWfChecks.loop r fe c value pins s=ret(tt,out)->CSOK mode env out/\exists fuel,
    checkDivModPinLoop(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env c value pins=ret tt.
Proof.
  induction pins as[|ps rest ih];intros c value s out hn hv hs hr;[discriminate|].
  cbn[CachedWfChecks.loop]in hr.
  rewrite(CachedWfPins.pin_reference fe env lookup),(CachedWfPins.certs_reference fe env lookup)in hr.
  destruct(divModPinGuard ps env c &&divModCertsGuard ps env c value)eqn:hg.
  - pose proof(proj1(andb_true_iff _ _)hg)as[hpin hcert].
    apply bind_run in hr as[ok[post[ha hr]]].
    destruct(variant c value ps s ok post hn hv hpin hs ha)as[hp[fa hfa]].
    destruct ok.
    + inversion hr;subst;split;[exact hp|exists fa];cbn[checkDivModPinLoop];rewrite hg,hfa;reflexivity.
    + destruct(ih c value post out hn hv hp hr)as[ho[fr hfr]];split;[exact ho|exists(Nat.max fa fr)].
      cbn[checkDivModPinLoop];rewrite hg,
        (CachedWfMonotonicity.variant mode fa(Nat.max fa fr)(Nat.le_max_l fa fr)env c value ps false hfa).
      cbn[bind ret];exact(CachedWfMonotonicity.loop mode fr(Nat.max fa fr)(Nat.le_max_r fa fr)env c value rest tt hfr).
  - destruct(ih c value s out hn hv hs hr)as[ho[f hf]];split;[exact ho|exists f];cbn[checkDivModPinLoop];rewrite hg;exact hf.
Qed.
Theorem check:forall pins after env2 c s out,
  (forall n,SourceIndex.find after n=Env_find env2 n)->
  (forall cv value hint,SourceIndex.find after c=Some(CIDefn cv value hint)->Frame 0 value)->
  Name_mem c CoreNative.natOpWfNames=true->CSOK mode env s->CachedWfChecks.check r pins fe after c s=ret(tt,out)->
  CSOK mode env out/\exists fuel,checkDivModPin(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins env env2 c=ret tt.
Proof.
  intros pins after env2 c s out lookup2 values hn hs hr;unfold CachedWfChecks.check in hr.
  rewrite(CachedWfPins.env_reference after env2 lookup2)in hr.
  destruct(divModEnvGuard env2 c)eqn:hg;[|discriminate].
  destruct(SourceIndex.find after c)as[ci|]eqn:hfind;[destruct ci as[cv|cv value hint|cv|cv caps|cv np nf|cv major prefix rules]|];try discriminate.
  destruct(loop pins c value s out hn(values cv value hint eq_refl)hs hr)as[ho[f hf]].
  split;[exact ho|exists f];unfold checkDivModPin;rewrite hg,<-lookup2,hfind;exact hf.
Qed.
End Simulation.
End CachedWfVariants.
Print Assumptions CachedWfVariants.loop.
Print Assumptions CachedWfVariants.check.
