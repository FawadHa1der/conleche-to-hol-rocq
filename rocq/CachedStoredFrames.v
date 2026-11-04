(** Stored syntax supplies frames for cached iota queries. Universe
    substitution preserves raw scopes even at partial universe lists. Nested
    pins are instantiated through the actual descending single-substitution
    spine, with every replacement frame derived from the call's arguments. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity IotaExecution MajorPreparation
  OpenSyntaxFacts SourceFrame SourceConstants SourceScopes CachedIotaLists CachedFireCheck.
Import ListNotations.
Unset Implicit Arguments.
Module CachedStoredFrames.
Import BlockInstallation BlockPositivity OpenSyntaxFacts SourceFrame.
Lemma levels_fvar:forall e ks us,hasFvar(instantiateLevels ks us e)=hasFvar e.
Proof. induction e;intros;cbn[instantiateLevels hasFvar];try reflexivity;try rewrite IHe;try rewrite IHe1,IHe2;try rewrite IHe3;reflexivity. Qed.
Lemma levels_bound:forall e ks us,bvarBound(instantiateLevels ks us e)=bvarBound e.
Proof. induction e;intros;cbn[instantiateLevels bvarBound];try reflexivity;try rewrite IHe;try rewrite IHe1,IHe2;try rewrite IHe3;reflexivity. Qed.
Lemma closed_levels:forall d ks us e,hasFvar e=false ->bvarBound e=0 ->Frame d(instantiateLevels ks us e).
Proof. intros;apply SourceConstants.closed_frame;[rewrite levels_fvar|rewrite levels_bound];assumption. Qed.
Theorem stored_type:forall env,SourceScopes.Scoped env ->forall n ci,Env_find env n=Some ci ->forall d us,
  Frame d(instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))).
Proof. intros env hs n ci h d us;destruct(proj1(hs n ci h))as[hp[hf hb]];apply closed_levels;assumption. Qed.
Lemma spine:forall args d e,Forall(Frame d)args ->WScoped d e ->LeavesBounded e ->bvarBound e<=length args ->
  Frame d(IotaExecution.instSpine args(length args-1)e).
Proof.
  induction args as[|a args ih];intros d e ha hw hl hb.
  - cbn[IotaExecution.instSpine];split;[exact hw|split;[cbn[length]in hb;lia|exact hl]].
  - inversion ha as[|? ? hfa hargs];subst;destruct hfa as[hwa[hba hla]].
    cbn[length]in hb;replace(length(a::args)-1)with(length args)by(cbn[length];lia).
    cbn[IotaExecution.instSpine];apply ih;[exact hargs| | |].
    + apply instantiate_wscoped;assumption.
    + apply instantiate_bounded_leaves;assumption.
    + apply bvarBound_instantiate1;assumption.
Qed.
Definition PinsScope rP pins:=Forall(fun p=>hasFvar p=false /\bvarBound p<=rP)pins.
Definition RulesScope env:=forall c cv mI rP rules,Env_find env c=Some(CIRec cv mI rP rules) ->
  rP<=mI+1 /\forall rl lvls pins,In rl rules ->rr_fire rl=FireNested lvls pins ->PinsScope rP pins.
Theorem comparands:forall env,RulesScope env ->forall c cv mI rP rules,
  Env_find env c=Some(CIRec cv mI rP rules) ->forall rl,In rl rules ->forall d us cvjLps args,
  length args=mI+1 ->Forall(Frame d)args ->
  Forall(Frame d)(snd(IotaExecution.recFireComparands rl(cv_lparams cv)us cvjLps args rP)).
Proof.
  intros env scopes c cv mI rP rules hrec rl hin d us cvjLps args hlen hargs.
  destruct(scopes c cv mI rP rules hrec)as[hfit hpins].
  unfold IotaExecution.recFireComparands;destruct(rr_fire rl)as[|lvls pins]eqn:hfire;cbn[snd].
  - apply CachedFireCheck.take_frames;exact hargs.
  - apply Forall_map;apply Forall_forall;intros p hp.
    pose proof(proj1(Forall_forall _ _)(hpins rl lvls pins hin hfire)p hp)as[hf hb].
    assert(hplen:length(firstn rP args)=rP)by(rewrite length_firstn,hlen;lia).
    replace(rP-1)with(length(firstn rP args)-1)by(rewrite hplen;reflexivity);apply spine.
    + apply CachedFireCheck.take_frames;exact hargs.
    + apply SourceConstants.closed_scoped;rewrite levels_fvar;exact hf.
    + intros leaf hl;rewrite(SourceConstants.closed_leaves _ ltac:(rewrite levels_fvar;exact hf))in hl;contradiction.
    + rewrite levels_bound,hplen;exact hb.
Qed.
End CachedStoredFrames.
Print Assumptions CachedStoredFrames.comparands.
