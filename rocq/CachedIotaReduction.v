(** Complete actual cached iota reducer, including indexed arity guards,
    raw-major preparation, full case-3 certificates and memoized stored RHS.
    The source cache invariant and stored syntax scopes are preserved. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall SourceIndex IotaExecution MajorPreparation
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement IotaRefinement MajorRefinement
  SourceFrame SourceScopes CachedState CachedInvariant CachedCoreCalls CachedFramedCalls
  CachedIotaLists CachedStoredFrames CachedMajorPreparation CachedIotaPrepared.
Import ListNotations.
Unset Implicit Arguments.
Module CachedIotaReduction.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement IotaExecution.
Definition iotaRecI mode r fe d e:CheckCM(option Expr):=match getAppFn e with
  |EConst c us=>match SourceIndex.find fe c with
    |Some(CIRec cv mI rP rules)=>let args:=getAppArgs e in
      if (length args=?mI+1)&&(length us=?length(cv_lparams cv))&&isSome(peelPis(mI+1)(cv_type cv))then
        bindC(CachedMajorPreparation.prepareMajorI mode r fe d c rules(nth mI args(EBVar 0)))(fun major=>
          CachedIotaPrepared.preparedI mode r fe d c cv mI rP rules us args major)
      else retC None|_=>retC None end|_=>retC None end.
Lemma nth_frame:forall d args,Forall(Frame d)args ->forall i default,i<length args ->Frame d(nth i args default).
Proof. intros d args ha i default hi;apply(proj1(Forall_forall _ _)ha);apply nth_In;exact hi. Qed.
Theorem simulation:forall mode env fe r,
  (forall n,SourceIndex.find fe n=Env_find env n) ->
  (forall n i,SourceIndex.findProj fe n i=Env_findProj env n i) ->
  CachedFramedCalls.Related mode env r ->SourceScopes.Scoped env ->CachedStoredFrames.RulesScope env ->
  forall s d e v out,CSOK mode env s ->Frame d e ->iotaRecI mode r fe d e s=ret(v,out) ->
  CSOK mode env out /\exists fuel,
  MajorPreparation.runIota mode(CoreReduction.majorCalls(CoreKnot.pureKnot mode fuel))env d e=ret v.
Proof.
  intros mode env fe r lookup projections calls scopes rules_scope s d e v out hs he hr.
  unfold iotaRecI in hr;unfold MajorPreparation.runIota,iotaRec.
  destruct(getAppFn e);try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  rewrite lookup in hr;destruct(Env_find env n)as[ci|]eqn:hrec;
    [|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  destruct ci as[cv|cv value hint|cv|cv caps|cv np nf|cv mI rP rules];
    try(inversion hr;subst;split;[exact hs|exists 0;reflexivity]).
  destruct((length(getAppArgs e)=?mI+1)&&(length l=?length(cv_lparams cv))&&isSome(peelPis(mI+1)(cv_type cv)))eqn:hguard;
    [|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  apply andb_true_iff in hguard as[hguard _];apply andb_true_iff in hguard as[hlen _];apply Nat.eqb_eq in hlen.
  pose proof(CachedIotaLists.args_frame d e he)as ha.
  assert(hmajor:Frame d(nth mI(getAppArgs e)(EBVar 0)))by(apply nth_frame;[exact ha|lia]).
  unfold bindC in hr;apply bind_ok in hr as[[major post][hp hr]];cbn[fst snd]in hr.
  destruct(CachedMajorPreparation.simulation mode env fe r lookup projections calls s d n rules(nth mI(getAppArgs e)(EBVar 0))major post hs hmajor hp)as[hs1[hfm[fm hpm]]].
  destruct(CachedIotaPrepared.simulation mode env fe r lookup calls scopes rules_scope post d n cv mI rP rules l(getAppArgs e)major v out hrec hlen hs1 ha hfm hr)as[ho[fi hpi]].
  split;[exact ho|exists(Nat.max fm fi)].
  rewrite(MajorRefinement.preparation _ _(MajorRefinement.major_calls _ _(CoreFuelMonotonicity.all_slots fm(Nat.max fm fi)(Nat.le_max_l fm fi)mode))mode env d n rules(nth mI(getAppArgs e)(EBVar 0))major hpm);cbn[bind ret].
  exact(IotaRefinement.prepared _ _(checker_refines _ _(CoreFuelMonotonicity.all_slots fi(Nat.max fm fi)(Nat.le_max_r fm fi)mode))mode env d cv mI rP rules l(getAppArgs e)major v hpi).
Qed.
End CachedIotaReduction.
Print Assumptions CachedIotaReduction.simulation.
