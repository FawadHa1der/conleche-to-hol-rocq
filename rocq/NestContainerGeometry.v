(** Scope geometry when a nested traversal truncates its progress stack.
    Root-only arguments permit the smaller root frame; container type
    instantiation inherits that frame independently of the guard depth. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity LevelCompare SourceFrame SourceScopes
  CachedStoredFrames NestCrestFrames NestContainerFrames.
Import ListNotations.
Unset Implicit Arguments.
Module NestContainerGeometry.
Import BlockInstallation BlockPositivity SourceFrame.
Local Opaque UniverseCompare.isEquiv UniverseCompare.leq.
Theorem parameters:forall ctx prog ds,Forall(Frame(hiAt ctx(length prog)))ds->
  Forall(Frame(hiAt ctx(length(nestWalkStack ctx prog ds))))ds.
Proof.
  intros ctx prog ds hs;unfold nestWalkStack;destruct(rootParams ctx ds)eqn:hr;[|exact hs].
  unfold rootParams in hr;apply Forall_forall;intros e he.
  apply(NestContainerFrames.lower(hiAt ctx(length prog))e);[apply(proj1(Forall_forall _ _)hs);exact he|].
  apply Nat.leb_le;exact(proj1(forallb_forall _ _)hr e he).
Qed.
Theorem instantiate:forall env ctx,SourceScopes.Scoped env->(forall n,ctxFind ctx n=Env_find env n)->
  forall queryDepth d key ni ty,Forall(Frame d)(keyArgs key)->
  nestInstType ctx queryDepth key=ret(ni,ty)->Frame d ty.
Proof.
  intros env ctx scopes lookup hi d key ni ty hs hr;unfold nestInstType in hr.
  apply bind_ok in hr as[cv[hc hr]];apply unwrap_ok in hc;rewrite lookup in hc.
  destruct(Env_find env(keyName key))as[ci|]eqn:hfind;[destruct ci|];try discriminate;inversion hc;subst cv.
  apply bind_ok in hr as[[][hg hr]];apply bind_ok in hr as[[][hg' hr]].
  apply bind_ok in hr as[out[ho hr]];apply unwrap_ok in ho.
  apply bind_ok in hr as[u[hu hr]];apply bind_ok in hr as[[][hn hr]];
    apply bind_ok in hr as[ok[hok hr]];apply bind_ok in hr as[[][hok' hr]];inversion hr;subst ty.
  apply(NestCrestFrames.instantiate(keyArgs key)(instantiateLevels(cv_lparams val)(keyLevels key)(cv_type val))out d hs);[|exact ho].
  exact(CachedStoredFrames.stored_type env scopes(keyName key)(CIInd val caps)hfind d(keyLevels key)).
Qed.
Lemma mapped_length:forall hi(grp:list(Name*Expr)),
  length(map fst grp)=length(mapIdx(fun i q=>EFVar(hi+i)(snd q))grp).
Proof. intros;unfold mapIdx;rewrite !length_map,length_combine,length_seq;lia. Qed.
Theorem images:forall hi(grp:list(Name*Expr))ds,Forall(Frame hi)ds->Forall(fun q=>Frame hi(snd q))grp->
  Forall(Frame(hi+length grp))(ds++mapIdx(fun i q=>EFVar(hi+i)(snd q))grp).
Proof.
  intros hi grp ds hd hg;apply Forall_app;split;[|apply NestContainerFrames.holes;exact hg].
  apply Forall_forall;intros e he;apply(NestContainerFrames.mono hi e);[apply(proj1(Forall_forall _ _)hd);exact he|lia].
Qed.
End NestContainerGeometry.
Print Assumptions NestContainerGeometry.instantiate.
