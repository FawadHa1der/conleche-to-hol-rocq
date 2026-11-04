(** Actual cached normalization of a whole application spine. The
    allocation-free arity guard is justified on every skipped iota attempt;
    bulk beta and successful iota hand off exactly one continued term. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex ListInstantiation BulkFold IotaExecution
  MajorPreparation CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement MajorRefinement
  SourceFrame SourceReduction SourceSpines SourceScopes SpinalReduction CachedState CachedInvariant
  CachedCoreCalls CachedFramedCalls CachedReductionSyntax CachedStoredFrames CachedIotaReduction CachedIotaFrames.
Import ListNotations.
Unset Implicit Arguments.
Module CachedSpinalReduction.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement SpinalReduction.
Definition Framed d st:=match st with Done e|Continue e=>Frame d e end.
Definition guardedIotaI mode r fe d e:CheckCM(option Expr):=
  if CachedReductionSyntax.iotaArityOk fe e then CachedIotaReduction.iotaRecI mode r fe d e else retC None.
Definition advanceI mode r fe d v a rest(next:Expr->CheckCM Step):CheckCM Step:=
  bindC(guardedIotaI mode r fe d(EApp v a))(fun red=>match red with
    |Some e=>retC(Continue(mkAppN e rest))|None=>next(EApp v a)end).
Definition advance mode r env d v a rest(next:Expr->Result Step):Result Step:=
  red<-MajorPreparation.runIota mode(CoreReduction.majorCalls r)env d(EApp v a);;
  match red with Some e=>ret(Continue(mkAppN e rest))|None=>next(EApp v a)end.
Fixpoint whnfAppI mode r fe d v args{struct args}:CheckCM Step:=match args with
  |[]=>retC(Done v)|a::rest=>match v with
    |ELam _ body=>CachedReductionSyntax.betaPeelI body[a]rest
    |_=>advanceI mode r fe d v a rest(fun e=>whnfAppI mode r fe d e rest)end end.
Lemma step_refines:forall args p q,CallsRefine p q ->forall mode env d v,
  Refines(whnfAppStep mode p env d v args)(whnfAppStep mode q env d v args).
Proof.
  induction args;intros;[apply reflexive|].
  destruct v;cbn[whnfAppStep];try apply reflexive.
  all:apply bind_refines;[apply MajorRefinement.iota;apply MajorRefinement.major_calls;exact H|].
  all:intros[red|];[apply reflexive|apply IHargs;exact H].
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis projections:forall n i,SourceIndex.findProj fe n i=Env_findProj env n i.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis ruleScopes:CachedStoredFrames.RulesScope env.
Hypothesis rhsScopes:CachedIotaFrames.RhsScope env.
Lemma guarded_simulation:forall s d e red out,CSOK mode env s ->Frame d e ->
  guardedIotaI mode r fe d e s=ret(red,out) ->CSOK mode env out /\
    (match red with Some v=>Frame d v|None=>True end) /\exists fuel,
    MajorPreparation.runIota mode(CoreReduction.majorCalls(CoreKnot.pureKnot mode fuel))env d e=ret red.
Proof.
  intros s d e red out hs he hr;unfold guardedIotaI in hr;destruct(CachedReductionSyntax.iotaArityOk fe e)eqn:ha.
  - destruct(CachedIotaReduction.simulation mode env fe r lookup projections calls scopes ruleScopes s d e red out hs he hr)as[ho hp].
    split;[exact ho|split;[|exact hp]];destruct red as[v|];[|exact I].
    eapply CachedIotaFrames.result_frame;[exact lookup|exact projections|exact calls|exact scopes|exact ruleScopes|exact rhsScopes|exact hs|exact he|exact hr].
  - inversion hr;subst;split;[exact hs|split;[exact I|exists 0]].
    exact(CachedReductionSyntax.arity_miss fe env lookup mode(CoreReduction.majorCalls(CoreKnot.pureKnot mode 0))d e ha).
Qed.
Lemma advance_simulation:forall args d next,
  (forall s v st out,CSOK mode env s ->Frame d v ->next v s=ret(st,out) ->
    CSOK mode env out /\Framed d st /\exists fuel,whnfAppStep mode(CoreKnot.pureKnot mode fuel)env d v args=ret st) ->
  forall s v a st out,CSOK mode env s ->Frame d v ->Frame d a ->Forall(Frame d)args ->
  advanceI mode r fe d v a args next s=ret(st,out) ->CSOK mode env out /\Framed d st /\exists fuel,
  advance mode(CoreKnot.pureKnot mode fuel)env d v a args(fun e=>whnfAppStep mode(CoreKnot.pureKnot mode fuel)env d e args)=ret st.
Proof.
  intros args d next ih s v a st out hs hv ha hargs hr;unfold advanceI,bindC in hr.
  apply bind_ok in hr as[[red post][hi hr]];cbn[fst snd]in hr.
  assert(happ:Frame d(EApp v a))by(apply SourceReduction.frame_app;auto).
  destruct(guarded_simulation s d(EApp v a)red post hs happ hi)as[hp[hfred[fi hpi]]].
  destruct red as[e|].
  - inversion hr;subst;split;[exact hp|split;[unfold Framed;apply SourceSpines.frame;auto|exists fi;unfold advance;rewrite hpi;reflexivity]].
  - destruct(ih post(EApp v a)st out hp happ hr)as[ho[hf[fr hpr]]].
    split;[exact ho|split;[exact hf|exists(Nat.max fi fr)]];unfold advance.
    rewrite(MajorRefinement.iota _ _(MajorRefinement.major_calls _ _(CoreFuelMonotonicity.all_slots fi(Nat.max fi fr)(Nat.le_max_l fi fr)mode))mode env d(EApp v a)None hpi);cbn[bind ret].
    exact(step_refines args _ _(CoreFuelMonotonicity.all_slots fr(Nat.max fi fr)(Nat.le_max_r fi fr)mode)mode env d(EApp v a)st hpr).
Qed.
Theorem simulation:forall args s d v st out,CSOK mode env s ->Frame d v ->Forall(Frame d)args ->
  whnfAppI mode r fe d v args s=ret(st,out) ->CSOK mode env out /\Framed d st /\exists fuel,
    whnfAppStep mode(CoreKnot.pureKnot mode fuel)env d v args=ret st.
Proof.
  induction args as[|a args ih];intros s d v st out hs hv hargs hr.
  - inversion hr;subst;split;[exact hs|split;[exact hv|exists 0;reflexivity]].
  - inversion hargs as[|? ? ha hrest];subst.
    assert(hnon:forall v,Frame d v ->advanceI mode r fe d v a args(fun e=>whnfAppI mode r fe d e args)s=ret(st,out) ->
      CSOK mode env out /\Framed d st /\exists fuel,
      advance mode(CoreKnot.pureKnot mode fuel)env d v a args(fun e=>whnfAppStep mode(CoreKnot.pureKnot mode fuel)env d e args)=ret st).
    { intros v' hv' hr';eapply advance_simulation;[|exact hs|exact hv'|exact ha|exact hrest|exact hr'].
      intros;eapply ih;[exact H|exact H0|exact hrest|exact H1]. }
    destruct v;try(exact(hnon _ hv hr)).
    destruct(CachedReductionSyntax.peel_effect args mode env s v2[a]st out hs hr)as[ho ->].
    split;[exact ho|split;[|exists 0;reflexivity]].
    unfold Framed;apply CachedReductionSyntax.peel_frame;[|exact hrest].
    rewrite BulkFold.cons,ListInstantiation.ListInstantiation.instantiateList_nil.
    apply SourceReduction.frame_lam in hv as[_[hw[hb hl]]];apply frame_instantiate;assumption.
Qed.
End Simulation.
End CachedSpinalReduction.
Print Assumptions CachedSpinalReduction.simulation.
