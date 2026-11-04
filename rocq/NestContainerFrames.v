(** Frames of stored nested-container types and their expanded groups.
    Lookup scopes and checked argument bounds suffice at arbitrary depth. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity LevelCompare MajorPreparation
  SourceFrame SourceScopes CachedStoredFrames NestCrestFrames.
Import ListNotations.
Unset Implicit Arguments.
Module NestContainerFrames.
Import BlockInstallation BlockPositivity MajorPreparation SourceFrame.
Local Opaque UniverseCompare.isEquiv UniverseCompare.leq.
Lemma mono:forall d e,Frame d e->forall d',d<=d'->Frame d' e.
Proof. intros d e[hw[hb hl]]d' hd;split;[eapply wscoped_mono;eassumption|auto]. Qed.
Lemma range_scoped:forall e d d',WScoped d e->fvarRange e<=d'->WScoped d' e.
Proof.
  induction e;intros d d' hw hr;unfold WScoped in *;cbn[wscopedB fvarRange]in *;try reflexivity.
  - apply andb_true_iff in hw as[hi ht];apply andb_true_iff;split;[apply Nat.ltb_lt;lia|exact ht].
  - apply andb_true_iff in hw as[ha hb];apply andb_true_iff;split;[apply(IHe1 d)|apply(IHe2 d)];auto;lia.
  - apply andb_true_iff in hw as[ha hb];apply andb_true_iff;split;[apply(IHe1 d)|apply(IHe2 d)];auto;lia.
  - apply andb_true_iff in hw as[ha hb];apply andb_true_iff;split;[apply(IHe1 d)|apply(IHe2 d)];auto;lia.
  - apply andb_true_iff in hw as[hab hc];apply andb_true_iff in hab as[ha hb].
    repeat rewrite andb_true_iff;repeat split;[apply(IHe1 d)|apply(IHe2 d)|apply(IHe3 d)];auto;lia.
  - apply(IHe d);assumption.
Qed.
Lemma lower:forall d e,Frame d e->forall d',fvarRange e<=d'->Frame d' e.
Proof. intros d e[hw[hb hl]]d' hd;split;[eapply range_scoped;eassumption|auto]. Qed.
Lemma range_guard:forall d hi xs,Forall(Frame d)xs->
  forallb(fun x=>(bvarBound x=?0)&&(fvarRange x<=?hi))xs=true->Forall(Frame hi)xs.
Proof.
  intros d hi xs hs hr;apply Forall_forall;intros e he;apply(lower d e);[apply(proj1(Forall_forall _ _)hs);exact he|].
  pose proof(proj1(forallb_forall _ _)hr e he)as hh;apply andb_true_iff in hh as[hb hf];apply Nat.leb_le;exact hf.
Qed.
Section Lookup.
Variables(env:Env)(ctx:NestCtx).
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Theorem instantiate:forall hi key ni ty,Forall(Frame hi)(keyArgs key)->
  nestInstType ctx hi key=ret(ni,ty)->Frame hi ty.
Proof.
  intros hi key ni ty hs hr;unfold nestInstType in hr.
  apply bind_ok in hr as[cv[hc hr]];apply unwrap_ok in hc;rewrite lookup in hc.
  destruct(Env_find env(keyName key))as[ci|]eqn:hfind;[destruct ci|];try discriminate;inversion hc;subst cv.
  apply bind_ok in hr as[[][hg hr]];apply bind_ok in hr as[[][hg' hr]].
  apply bind_ok in hr as[out[ho hr]];apply unwrap_ok in ho.
  apply bind_ok in hr as[u[hu hr]];apply bind_ok in hr as[[][hn hr]];
    apply bind_ok in hr as[ok[hok hr]];apply bind_ok in hr as[[][hok' hr]];inversion hr;subst ty.
  apply(NestCrestFrames.instantiate(keyArgs key)(instantiateLevels(cv_lparams val)(keyLevels key)(cv_type val))out hi hs);[|exact ho].
  exact(CachedStoredFrames.stored_type env scopes(keyName key)(CIInd val caps)hfind hi(keyLevels key)).
Qed.
Theorem grow:forall names hi us ds grp out,Forall(Frame hi)ds->Forall(fun q=>Frame hi(snd q))grp->
  nestGrowGroup ctx hi us ds names grp=ret out->Forall(fun q=>Frame hi(snd q))out.
Proof.
  intro names;induction names;intros hi us ds grp out hd hg hr;cbn[nestGrowGroup]in hr;[inversion hr;subst;exact hg|].
  apply bind_ok in hr as[[ni ty][ht hr]].
  apply( IHnames hi us ds(grp++[(a,ty)])out hd);[|exact hr].
  apply Forall_app;split;[exact hg|constructor;[exact(instantiate hi(mkNestKey a us ds)ni ty hd ht)|constructor]].
Qed.
End Lookup.
Theorem holes:forall hi(grp:list(Name*Expr)),Forall(fun q=>Frame hi(snd q))grp->
  Forall(Frame(hi+length grp))(mapIdx(fun i q=>EFVar(hi+i)(snd q))grp).
Proof.
  intros hi grp hg;unfold mapIdx;apply Forall_map,Forall_forall;intros[i[n ty]]hin;cbn[fst snd].
  apply in_combine_l in hin as hi';apply in_seq in hi';cbn[length]in hi'.
  pose proof(in_combine_r _ _ _ _ hin)as ht.
  pose proof(proj1(Forall_forall _ _)hg(n,ty)ht)as[hw[hb hl]];cbn[snd]in *.
  split;[apply andb_true_iff;split;[apply Nat.ltb_lt;lia|exact(wscoped_mono ty hi(hi+i)ltac:(lia)hw)]|split;[reflexivity|]].
  intros leaf hleaf;destruct hleaf as[he|h];[inversion he;subst;exact hb|exact(hl leaf h)].
Qed.
End NestContainerFrames.
Print Assumptions NestContainerFrames.grow.
Print Assumptions NestContainerFrames.holes.
