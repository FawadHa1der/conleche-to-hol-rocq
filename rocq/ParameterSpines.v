(** Canonical parameter instantiation through a retained field telescope.
    This proves the exact parameter prefix used by whole-application
    replacement from the original constructor residue guard. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity ParameterReading ReplacementSpines.
Import ListNotations.
Unset Implicit Arguments.
Module ParameterSpines.
Import BlockInstallation BlockPositivity ReplacementSpines.
Module B:=InductiveBlocks.
Fixpoint substParams e args off:=match args with
  |[]=>e|a::args=>substParams(instantiate1 e a(off+length args))args off end.
Lemma instantiate1_apps:forall xs f a k,
  instantiate1(mkAppN f xs)a k=mkAppN(instantiate1 f a k)(map(fun x=>instantiate1 x a k)xs).
Proof. induction xs;intros;simpl;[reflexivity|apply IHxs]. Qed.
Lemma substParams_apps:forall args e xs off,
  substParams(mkAppN e xs)args off=mkAppN(substParams e args off)(map(fun x=>substParams x args off)xs).
Proof.
  induction args;intros e xs off;cbn[substParams];[rewrite map_id;reflexivity|].
  rewrite instantiate1_apps,IHargs,map_map;reflexivity.
Qed.
Lemma substParams_const:forall args off c us,substParams(EConst c us)args off=EConst c us.
Proof. induction args;intros;simpl;[reflexivity|apply IHargs]. Qed.
Lemma substParams_fvar:forall args off i ty,substParams(EFVar i ty)args off=EFVar i ty.
Proof. induction args;intros;simpl;[reflexivity|apply IHargs]. Qed.
Theorem instPisWith_strip:forall args e result nf fields body,
  B.stripPis(length args+nf)e=Some(fields,body)->instPisWith args e=Some result ->
  exists fs,B.stripPis nf result=Some(fs,substParams body args nf).
Proof.
  induction args as[|a args ih];intros e result nf fields body hs hr.
  - cbn[instPisWith]in hr;inversion hr;subst;exists fields;exact hs.
  - destruct e;try discriminate;cbn[length Nat.add B.stripPis]in hs.
    destruct(B.stripPis(length args+nf)e2)as[[ads z]|]eqn:hz;try discriminate;inversion hs;subst fields z.
    destruct(ParameterTelescopeReading.stripPis_instantiate1(length args+nf)e2 ads body hz a 0)as[gs hg];cbn[Nat.add]in hg.
    cbn[substParams];replace(nf+length args)with(length args+nf)by lia.
    exact(ih(instantiate1 e2 a 0)result nf gs(instantiate1 body a(length args+nf))hg hr).
Qed.
Theorem substParams_parameter:forall n i b off,i<n ->
  substParams(EBVar(off+n-1-i))(map(fun j=>EFVar j(ESort LZero))(seq b n))off=EFVar(b+i)(ESort LZero).
Proof.
  induction n;intros i b off hi;[lia|].
  cbn[seq map substParams];rewrite length_map,length_seq;destruct i as[|i].
  - replace(off+S n-1-0)with(off+n)by lia;cbn[instantiate1];rewrite Nat.eqb_refl,substParams_fvar;f_equal;lia.
  - replace(off+S n-1-S i)with(off+n-1-i)by lia.
    assert(he:(off+n-1-i =? off+n)=false)by(apply Nat.eqb_neq;lia).
    assert(hl:(off+n <? off+n-1-i)=false)by(apply Nat.ltb_ge;lia).
    cbn[instantiate1];rewrite he,hl,IHn by lia;f_equal;lia.
Qed.
Theorem substParams_prefix:forall n off,
  map(fun x=>substParams x(nestPhs n)off)(structPsAt off n)=nestPhs n.
Proof.
  intros n off;unfold structPsAt,nestPhs;rewrite map_map;apply map_ext_in;intros i hi;apply in_seq in hi.
  pose proof(substParams_parameter n i 0 off ltac:(lia))as he;cbn[Nat.add]in he;exact he.
Qed.
Theorem substituted_return:forall c us np nf body,
  getAppFn body=EConst c us->firstn np(getAppArgs body)=structPsAt nf np ->
  substParams body(nestPhs np)nf=
  mkAppN(EConst c us)(nestPhs np++map(fun x=>substParams x(nestPhs np)nf)(skipn np(getAppArgs body))).
Proof.
  intros c us np nf body hh hp;rewrite <-(mkAppN_getApp body)at 1;rewrite substParams_apps,hh,substParams_const.
  rewrite <-(firstn_skipn np(getAppArgs body))at 1;rewrite map_app,hp,substParams_prefix;reflexivity.
Qed.
End ParameterSpines.
Print Assumptions ParameterSpines.substituted_return.
