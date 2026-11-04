(** Left-to-right shared-state recurrence certification and the exact
    structural native gate. Successful comparisons are combined at one
    finite source fuel; false is retained as an ordinary result. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement
  CoreNative SourceFrame SourceBinder SourceIndex NatOperationChecks NatSubstitution NatEquationFragment
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks CachedNatPins.
Import ListNotations.
Unset Implicit Arguments.
Module CachedNatEquations.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module N:=NatOperationChecks.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Fixpoint certify r equations:CheckCM bool:=match equations with
  |[]=>retC true|(a,b)::rest=>bindC(CachedCoreCalls.defeq r 2 a b)(fun ok=>if ok then certify r rest else retC false)end.
Definition structural r (fe:SourceIndex.Indexed) after c:CheckCM unit:=
  if Name_mem c CoreNative.natOpNames then
  bindC(lift(BlockInstallation.guard(CachedNatPins.guard after c &&forallb(CachedNatPins.stored after)(N.natOpDeps c))Unsupported NativeNatUnsupported))(fun _=>
  match SourceIndex.find after c with
  |Some(CIDefn _ value _)=>bindC(certify r(map(fun ab=>(N.substConst0 c value(fst ab),N.substConst0 c value(snd ab)))(N.natOpEquations 0 c)))
    (fun ok=>lift(BlockInstallation.guard ok Unsupported NativeNatUnsupported))
  |_=>lift(fail Internal NativeNatUnsupported)end)else retC tt.
Lemma monotone:forall mode f g,f<=g->forall env eqs,
  Refines(N.certifyNatEqs(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env eqs)
    (N.certifyNatEqs(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env eqs).
Proof.
  intros mode f g h env eqs;induction eqs as[|[a b]rest ih];[apply reflexive|].
  cbn[N.certifyNatEqs];apply bind_refines;[apply equal_refines,CoreFuelMonotonicity.all_slots;exact h|intro ok;destruct ok;[exact ih|apply reflexive]].
Qed.
Lemma structural_monotone:forall mode f g,f<=g->forall env env2 c,
  Refines(N.checkStructural(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env env2 c)
    (N.checkStructural(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env env2 c).
Proof.
  intros;unfold N.checkStructural;destruct(Name_mem c CoreNative.natOpNames);[|apply reflexive].
  apply bind_refines;[apply reflexive|intro].
  destruct(Env_find env2 c)as[ci|];[destruct ci|];try apply reflexive.
  apply bind_refines;[apply monotone;assumption|intro;apply reflexive].
Qed.
Lemma substituted_frames:forall c value,Frame 0 value->
  Forall(fun ab=>Frame 2(fst ab)/\Frame 2(snd ab))
    (map(fun ab=>(N.substConst0 c value(fst ab),N.substConst0 c value(snd ab)))(N.natOpEquations 0 c)).
Proof.
  intros c value hv;apply Forall_map,Forall_forall;intros ab hin;cbn[fst snd].
  destruct(NatEquationFragment.equation_spec c ab hin)as[[hm1[h1 hl1]][hm2[h2 hl2]]].
  assert(hv2:Frame 2 value)by(apply SourceBinder.frame_weaken,SourceBinder.frame_weaken;exact hv).
  split;apply NatSubstitution.frame;assumption.
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem certify_success:forall eqs s b out,CSOK mode env s->Forall(fun ab=>Frame 2(fst ab)/\Frame 2(snd ab))eqs->
  certify r eqs s=ret(b,out)->CSOK mode env out /\exists fuel,
    N.certifyNatEqs(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env eqs=ret b.
Proof.
  induction eqs as[|[a b]rest ih];intros s v out hs hf hr.
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
  - inversion hf as[|x xs hab hrest];subst;destruct hab as[ha hb];cbn[fst snd]in ha,hb.
    cbn[certify]in hr;apply bind_run in hr as[ok[post[he hr]]].
    destruct(CachedFramedCalls.comparison mode env r calls s 2 a b hs ha hb ok post he)as[hp[fe hfe]].
    destruct ok.
    + destruct(ih post v out hp hrest hr)as[ho[fr hfr]];split;[exact ho|exists(Nat.max fe fr)].
      cbn[N.certifyNatEqs CoreReduction.checkerOps opDefEq].
      rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots fe(Nat.max fe fr)(Nat.le_max_l fe fr)mode)env 2 a b true hfe).
      cbn[bind ret];exact(monotone mode fr(Nat.max fe fr)(Nat.le_max_r fe fr)env rest v hfr).
    + inversion hr;subst;split;[exact hp|exists fe];cbn[N.certifyNatEqs CoreReduction.checkerOps opDefEq];rewrite hfe;reflexivity.
Qed.
Theorem structural_success:forall fe after env2 c s out,
  (forall n,SourceIndex.find after n=Env_find env2 n)->
  (forall cv value hint,SourceIndex.find after c=Some(CIDefn cv value hint)->Frame 0 value)->
  CSOK mode env s->structural r fe after c s=ret(tt,out)->
  CSOK mode env out /\exists fuel,N.checkStructural(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env env2 c=ret tt.
Proof.
  intros fe after env2 c s out lookup values hs hr;unfold structural in hr.
  destruct(Name_mem c CoreNative.natOpNames)eqn:hn.
  - apply bind_run in hr as[[][post[hg hr]]];apply lift_run in hg as[hg hp];subst post.
    destruct(SourceIndex.find after c)as[ci|]eqn:hfind;[destruct ci as[cv|cv value hint|cv|cv caps|cv np nf|cv major prefix rules]|];try discriminate.
    apply bind_run in hr as[ok[post[he hr]]];apply lift_run in hr as[hb ho];subst post.
    apply guard_ok in hb as[-> _].
    destruct(certify_success _ s true out hs(substituted_frames c value(values cv value hint eq_refl))he)as[ho[f hf]].
    split;[exact ho|exists f];unfold N.checkStructural;rewrite hn.
    rewrite(CachedNatPins.guard_reference after env2 lookup),
      (CachedNatPins.dependencies_reference after env2 lookup)in hg.
    rewrite hg;cbn[bind ret];rewrite <-lookup,hfind,hf;reflexivity.
  - inversion hr;subst out;split;[exact hs|exists 0];unfold N.checkStructural;rewrite hn;reflexivity.
Qed.
End Simulation.
End CachedNatEquations.
Print Assumptions CachedNatEquations.structural_success.
