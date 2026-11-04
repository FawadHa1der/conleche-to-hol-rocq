(** The actual shared-state reduce* certificate, with both comparisons
    made against the old environment and the stored-shape check against
    the read-only post-install overlay. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement
  SourceFrame SourceConstants SourceBinder SourceReduction SourceTrustStage SourceIndex
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks CachedAxiomPins.
Unset Implicit Arguments.
Module CachedReduceCertificate.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module T:=SourceTrustStage.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Definition check r fe after c value:CheckCM unit:=
  bindC(lift(guard(CachedAxiomPins.reduceStored after c &&CachedAxiomPins.reduceElem fe c)Unsupported CoreReductionUnsupported))(fun _=>
  bindC(lift(guard(CachedAxiomPins.reduceGuard fe c)Unsupported UnresolvedConstant))(fun _=>
  bindC(CachedCoreCalls.defeq r 0 value(T.reduceDeclPin c))(fun okPin=>
  bindC(lift(guard okPin Unsupported CoreReductionUnsupported))(fun _=>
  bindC(CachedCoreCalls.defeq r 1(EApp value(T.reduceCertVar c))(T.reduceCertVar c))(fun ok=>
  lift(guard ok Internal CoreReductionUnsupported)))))).
Lemma pin_frame:forall c,Frame 0(T.reduceDeclPin c).
Proof.
  intro;unfold T.reduceDeclPin;destruct(Name_eqb c T.reduceNatName);apply SourceConstants.closed_frame;reflexivity.
Qed.
Lemma variable_frame:forall c,Frame 1(T.reduceCertVar c).
Proof.
  intro;unfold T.reduceCertVar;apply SourceBinder.frame_new;unfold T.reduceElemTy;
    destruct(Name_eqb c T.reduceNatName);apply SourceConstants.closed_frame;reflexivity.
Qed.
Lemma monotone:forall mode f g,f<=g->forall env env2 c value,
  Refines(T.checkReducePin(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env env2 c value)
    (T.checkReducePin(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env env2 c value).
Proof.
  intros;unfold T.checkReducePin;do 2(apply bind_refines;[apply reflexive|intro]).
  apply bind_refines;[apply equal_refines,CoreFuelMonotonicity.all_slots;assumption|intro].
  apply bind_refines;[apply reflexive|intro].
  apply bind_refines;[apply equal_refines,CoreFuelMonotonicity.all_slots;assumption|intro;apply reflexive].
Qed.
Section Simulation.
Variables(mode:CheckMode)(env env2:Env)(fe after:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis lookup2:forall n,SourceIndex.find after n=Env_find env2 n.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem success:forall s c value out,CSOK mode env s->Frame 0 value->check r fe after c value s=ret(tt,out)->
  CSOK mode env out /\exists fuel,T.checkReducePin(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env env2 c value=ret tt.
Proof.
  intros s c value out hs hv hr;unfold check in hr.
  apply bind_run in hr as[[][s1[hg hr]]];apply lift_run in hg as[hg h1];subst s1.
  apply bind_run in hr as[[][s1[hp hr]]];apply lift_run in hp as[hp h1];subst s1.
  apply bind_run in hr as[b[s1[hd hr]]].
  apply bind_run in hr as[[][s2[hb hr]]];apply lift_run in hb as[hb h2];subst s2.
  apply guard_ok in hb as[-> _].
  apply bind_run in hr as[b[s2[he hr]]];apply lift_run in hr as[hb hout];subst s2.
  apply guard_ok in hb as[-> _].
  destruct(CachedFramedCalls.comparison mode env r calls s 0 value(T.reduceDeclPin c)hs hv(pin_frame c)true s1 hd)as[h1[f0 hf0]].
  assert(ha:Frame 1(EApp value(T.reduceCertVar c)))by
    (apply SourceReduction.frame_app;split;[apply SourceBinder.frame_weaken;exact hv|apply variable_frame]).
  destruct(CachedFramedCalls.comparison mode env r calls s1 1(EApp value(T.reduceCertVar c))(T.reduceCertVar c)
    h1 ha(variable_frame c)true out he)as[ho[f1 hf1]].
  split;[exact ho|exists(Nat.max f0 f1)].
  rewrite(CachedAxiomPins.stored_reference after env2 lookup2),
    (CachedAxiomPins.elem_reference fe env lookup)in hg.
  rewrite(CachedAxiomPins.guard_reference fe env lookup)in hp.
  unfold T.checkReducePin;rewrite hg,hp;cbn[bind ret CoreReduction.checkerOps opDefEq].
  rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots f0(Nat.max f0 f1)(Nat.le_max_l f0 f1)mode)
    env 0 value(T.reduceDeclPin c)true hf0);cbn[guard bind ret].
  rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots f1(Nat.max f0 f1)(Nat.le_max_r f0 f1)mode)
    env 1(EApp value(T.reduceCertVar c))(T.reduceCertVar c)true hf1);reflexivity.
Qed.
End Simulation.
End CachedReduceCertificate.
Print Assumptions CachedReduceCertificate.success.
