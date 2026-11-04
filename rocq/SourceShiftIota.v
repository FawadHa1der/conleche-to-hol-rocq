(** Complete actual iota execution under source depth renaming, including
    major preparation, all firing checks and stored-RHS instantiation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall IotaExecution MajorPreparation CoreReduction SourceFrame SourceScopes SourceSpines
  SourceShift SourceShiftCalls SourceShiftLists SourceShiftReduction SourceShiftFireCheck SourceShiftMajorPreparation
  CachedStoredFrames CachedIotaReduction CachedIotaFrames.
Unset Implicit Arguments.
Module SourceShiftIota.
Import BlockInstallation SourceFrame SourceShift SourceShiftCalls.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis rules_scope:CachedStoredFrames.RulesScope env.
Hypothesis rhs_scope:CachedIotaFrames.RhsScope env.
Theorem prepared:forall mode c cv mI rP rules us xs major p d,
  Env_find env c=Some(CIRec cv mI rP rules) ->length xs=mI+1 ->p<=d ->Forall(Frame d)xs ->Frame d major ->
  IotaExecution.iotaPrepared mode(CoreReduction.checkerOps r)env(S d)cv mI rP rules us(map(shift p)xs)(shift p major)=
  mapResult(option_map(shift p))(IotaExecution.iotaPrepared mode(CoreReduction.checkerOps r)env d cv mI rP rules us xs major).
Proof.
  intros mode c cv mI rP rules us xs major p d hrec hlen hpd hx hm;unfold IotaExecution.iotaPrepared;rewrite SourceShift.head.
  destruct(getAppFn major);cbn[shift];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - destruct(Env_find env n)as[ci|]eqn:hctor;[destruct ci as[cvA|cvD value hint|cvT|cvI caps|val np nf|cvR mi rp rs]|];try reflexivity.
    destruct(find(fun rl=>Name_eqb(rr_ctor rl)n)rules)as[rl|]eqn:hfind;[|reflexivity].
    pose proof(proj1(find_some _ _ hfind))as hin.
    rewrite SourceShift.args,length_map;destruct(length(getAppArgs major)=?rr_ctorParams rl+rr_nfields rl);[|reflexivity].
    rewrite(SourceShiftFireCheck.fire env r shifts frames scopes rules_scope mode c cv mI rP rules n val np nf rl us l xs(getAppArgs major)p d
      hrec hctor hin hlen hpd hx(SourceShiftLists.args_frame d major hm)).
    destruct(IotaExecution.fireCheck mode(CoreReduction.checkerOps r)env d cv mI rP rl val us l xs(getAppArgs major))as[err|ok];[reflexivity|];cbn[bind ret];destruct ok;[|reflexivity].
    cbn[mapResult ret option_map];rewrite firstn_map,skipn_map,SourceShift.apps,map_app,SourceShift.levels.
    pose proof(proj1(Forall_forall _ _)(rhs_scope c cv mI rP rules hrec)rl hin)as[hf hb].
    rewrite SourceShift.closed_self by exact hf;reflexivity.
Qed.
Theorem prepared_frame:forall mode c cv mI rP rules us xs major d v,
  Env_find env c=Some(CIRec cv mI rP rules) ->Forall(Frame d)xs ->Frame d major ->
  IotaExecution.iotaPrepared mode(CoreReduction.checkerOps r)env d cv mI rP rules us xs major=ret(Some v) ->Frame d v.
Proof.
  intros mode c cv mI rP rules us xs major d v hrec hx hm hr;unfold IotaExecution.iotaPrepared in hr.
  destruct(getAppFn major);try discriminate;destruct(Env_find env n)as[ci|];[destruct ci|];try discriminate.
  destruct(find(fun rl=>Name_eqb(rr_ctor rl)n)rules)as[rl|]eqn:hfind;[|discriminate];pose proof(proj1(find_some _ _ hfind))as hin.
  destruct(length(getAppArgs major)=?rr_ctorParams rl+rr_nfields rl);[|discriminate].
  apply bind_ok in hr as[ok[hok hr]];destruct ok;[|discriminate];inversion hr;subst v.
  apply SourceSpines.frame;split.
  - pose proof(proj1(Forall_forall _ _)(rhs_scope c cv mI rP rules hrec)rl hin)as[hf hb];apply CachedStoredFrames.closed_levels;assumption.
  - apply Forall_app;split;[apply SourceShiftLists.first_frames;exact hx|apply SourceShiftLists.skip_frames,SourceShiftLists.args_frame;exact hm].
Qed.
Theorem run:forall mode p d e,p<=d ->Frame d e ->
  MajorPreparation.runIota mode(CoreReduction.majorCalls r)env(S d)(shift p e)=
  mapResult(option_map(shift p))(MajorPreparation.runIota mode(CoreReduction.majorCalls r)env d e).
Proof.
  intros mode p d e hpd he;unfold MajorPreparation.runIota,IotaExecution.iotaRec;rewrite SourceShift.head.
  destruct(getAppFn e);cbn[shift];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - destruct(Env_find env n)as[ci|]eqn:hrec;[destruct ci|];try reflexivity.
    rewrite SourceShift.args,length_map.
    destruct((length(getAppArgs e)=?majorIdx+1)&&(length l=?length(cv_lparams val))&&isSome(IotaExecution.peelPis(majorIdx+1)(cv_type val)))eqn:hguard;[|reflexivity].
    apply andb_true_iff in hguard as[hg _];apply andb_true_iff in hg as[hlen _];apply Nat.eqb_eq in hlen.
    pose proof(SourceShiftLists.args_frame d e he)as hx.
    assert(hmajor:Frame d(nth majorIdx(getAppArgs e)(EBVar 0)))by(apply CachedIotaReduction.nth_frame;[exact hx|lia]).
    pose proof(map_nth(shift p)(getAppArgs e)(EBVar 0)majorIdx)as hn;cbn[shift]in hn;rewrite hn.
    eapply bind_map;[apply SourceShiftMajorPreparation.prepare;[exact shifts|exact frames|exact hpd|exact hmajor]|intros major hm].
    eapply prepared;[exact hrec|exact hlen|exact hpd|exact hx|eapply SourceShiftMajorPreparation.prepare_frame;[exact frames|exact hmajor|exact hm]].
Qed.
Theorem run_frame:forall mode d e v,Frame d e ->MajorPreparation.runIota mode(CoreReduction.majorCalls r)env d e=ret(Some v) ->Frame d v.
Proof.
  intros mode d e v he hr;unfold MajorPreparation.runIota,IotaExecution.iotaRec in hr.
  destruct(getAppFn e);try discriminate;destruct(Env_find env n)as[ci|]eqn:hrec;[destruct ci|];try discriminate.
  destruct((length(getAppArgs e)=?majorIdx+1)&&(length l=?length(cv_lparams val))&&isSome(IotaExecution.peelPis(majorIdx+1)(cv_type val)))eqn:hguard;[|discriminate].
  apply andb_true_iff in hguard as[hg _];apply andb_true_iff in hg as[hlen _];apply Nat.eqb_eq in hlen.
  pose proof(SourceShiftLists.args_frame d e he)as hx.
  assert(hmajor:Frame d(nth majorIdx(getAppArgs e)(EBVar 0)))by(apply CachedIotaReduction.nth_frame;[exact hx|lia]).
  apply bind_ok in hr as[major[hm hr]];eapply prepared_frame;
    [exact hrec|exact hx|eapply SourceShiftMajorPreparation.prepare_frame;[exact frames|exact hmajor|exact hm]|exact hr].
Qed.
End Simulation.
End SourceShiftIota.
Print Assumptions SourceShiftIota.run.
Print Assumptions SourceShiftIota.run_frame.
