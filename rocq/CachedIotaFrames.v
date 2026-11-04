(** Iota reduct frames come from stored RHS closure and the actual prepared
    major's argument frames. This is purely syntactic and works in both
    checker modes, without assuming a semantic reduction theorem. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceIndex IotaExecution IotaRunFacts
  SourceFrame SourceSpines SourceScopes CoreReduction CoreKnot CachedState CachedInvariant
  CachedCoreCalls CachedFramedCalls CachedIotaLists CachedFireCheck CachedStoredFrames
  CachedMajorPreparation CachedIotaPrepared CachedIotaReduction.
Import ListNotations.
Unset Implicit Arguments.
Module CachedIotaFrames.
Import BlockInstallation BlockPositivity SourceFrame CachedState CachedInvariant IotaExecution.
Definition RhsScope env:=forall c cv mI rP rules,Env_find env c=Some(CIRec cv mI rP rules) ->
  Forall(fun rl=>hasFvar(rr_rhs rl)=false /\bvarBound(rr_rhs rl)=0)rules.
Theorem prepared:forall env,RhsScope env ->forall mode ops d c cv mI rP rules us args major reduct,
  Env_find env c=Some(CIRec cv mI rP rules) ->Forall(Frame d)args ->Frame d major ->
  iotaPrepared mode ops env d cv mI rP rules us args major=ret(Some reduct) ->Frame d reduct.
Proof.
  intros env scopes mode ops d c cv mI rP rules us args major reduct hrec ha hm hr.
  destruct(IotaRunFacts.prepared_success _ _ _ _ _ _ _ _ _ _ _ _ hr)as[cj[usj[cvj[np[nf[rl[hh[hc[hfind[hlen[hfire ->]]]]]]]]]]].
  pose proof(proj1(find_some _ _ hfind))as hin.
  destruct(proj1(Forall_forall _ _)(scopes c cv mI rP rules hrec)rl hin)as[hf hb].
  apply SourceSpines.frame;split;[apply CachedStoredFrames.closed_levels;assumption|].
  apply Forall_app;split;[apply CachedFireCheck.take_frames;exact ha|].
  apply CachedIotaLists.skip_frames,CachedIotaLists.args_frame;exact hm.
Qed.
Theorem result_frame:forall mode env fe r,
  (forall n,SourceIndex.find fe n=Env_find env n) ->
  (forall n i,SourceIndex.findProj fe n i=Env_findProj env n i) ->
  CachedFramedCalls.Related mode env r ->SourceScopes.Scoped env ->CachedStoredFrames.RulesScope env ->RhsScope env ->
  forall s d e v out,CSOK mode env s ->Frame d e ->CachedIotaReduction.iotaRecI mode r fe d e s=ret(Some v,out) ->Frame d v.
Proof.
  intros mode env fe r lookup projections calls scopes ruleScopes rhsScopes s d e v out hs he hr.
  unfold CachedIotaReduction.iotaRecI in hr;destruct(getAppFn e);try discriminate.
  rewrite lookup in hr;destruct(Env_find env n)as[ci|]eqn:hrec;[|discriminate].
  destruct ci as[cv|cv value hint|cv|cv caps|cv np nf|cv mI rP rules];try discriminate.
  destruct((length(getAppArgs e)=?mI+1)&&(length l=?length(cv_lparams cv))&&isSome(peelPis(mI+1)(cv_type cv)))eqn:hguard;[|discriminate].
  apply andb_true_iff in hguard as[hguard _];apply andb_true_iff in hguard as[hlen _];apply Nat.eqb_eq in hlen.
  pose proof(CachedIotaLists.args_frame d e he)as ha.
  assert(hmajor:Frame d(nth mI(getAppArgs e)(EBVar 0)))by(apply CachedIotaReduction.nth_frame;[exact ha|lia]).
  unfold bindC in hr;apply bind_ok in hr as[[major post][hp hr]];cbn[fst snd]in hr.
  destruct(CachedMajorPreparation.simulation mode env fe r lookup projections calls s d n rules(nth mI(getAppArgs e)(EBVar 0))major post hs hmajor hp)as[hs1[hfm[fm hpm]]].
  destruct(CachedIotaPrepared.simulation mode env fe r lookup calls scopes ruleScopes post d n cv mI rP rules l(getAppArgs e)major(Some v)out hrec hlen hs1 ha hfm hr)as[ho[fi hpi]].
  exact(prepared env rhsScopes mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fi))d n cv mI rP rules l(getAppArgs e)major v hrec ha hfm hpi).
Qed.
End CachedIotaFrames.
Print Assumptions CachedIotaFrames.result_frame.
