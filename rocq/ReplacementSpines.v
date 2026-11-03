(** Whole-application replacement consumes exactly the canonical parameter
    prefix and preserves every subsequent index argument. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity ReplacementReading.
Import ListNotations.
Unset Implicit Arguments.
Module ReplacementSpines.
Import BlockInstallation BlockPositivity WholeApplicationReading.
Lemma mkAppN_append:forall xs ys f,mkAppN f(xs++ys)=mkAppN(mkAppN f xs)ys.
Proof. induction xs;intros;simpl;[reflexivity|apply IHxs]. Qed.
Lemma getAppFn_apps:forall xs f,getAppFn(mkAppN f xs)=getAppFn f.
Proof. induction xs;intros;simpl;[reflexivity|rewrite IHxs;reflexivity]. Qed.
Lemma getAppArgs_apps:forall xs f,getAppArgs(mkAppN f xs)=getAppArgs f++xs.
Proof. induction xs;intros;simpl;[rewrite app_nil_r;reflexivity|rewrite IHxs;simpl;rewrite <-app_assoc;reflexivity]. Qed.
Lemma phApp_shape:forall n e b c us,phApp b e n=Some(c,us)->
  getAppFn e=EConst c us /\ length(getAppArgs e)=n.
Proof.
  induction n;intros e b c us hh;destruct e;cbn[phApp]in hh;try discriminate.
  - inversion hh;subst;split;reflexivity.
  - destruct e2;discriminate.
  - destruct e2;try discriminate;destruct(n0 =? b+n);try discriminate.
    destruct(IHn e1 b c us hh)as[hf hl];simpl;rewrite length_app;simpl;split;[exact hf|lia].
Qed.
Lemma phApp_parameters:forall n b c us,
  phApp b(mkAppN(EConst c us)(map(fun i=>EFVar i(ESort LZero))(seq b n)))n=Some(c,us).
Proof.
  induction n;intros b c us;[reflexivity|].
  rewrite seq_S,map_app,mkAppN_append;cbn[map mkAppN phApp];rewrite Nat.eqb_refl;apply IHn.
Qed.
Lemma appHole_over:forall f b n e,n<length(getAppArgs e)->appHole f b n e=None.
Proof.
  intros f b n e hn;unfold appHole;destruct(phApp b e n)as[[c us]|]eqn:hh;[|reflexivity].
  destruct(phApp_shape n e b c us hh)as[_ hl];lia.
Qed.
Lemma replaceApps_hit:forall f b n e h,appHole f b n e=Some h->replaceApps f b n e=h.
Proof.
  intros f b n e h hh;pose proof(appHole_origin f b n e h hh)as[c[us[hp hf]]].
  destruct e;try(destruct n;discriminate);cbn[replaceApps];rewrite hh;reflexivity.
Qed.
Theorem replaceApps_indices:forall xs f b n head,n<=length(getAppArgs head) ->
  replaceApps f b n(mkAppN head xs)=mkAppN(replaceApps f b n head)(map(replaceApps f b n)xs).
Proof.
  induction xs as[|a xs ih];intros f b n head hn;[reflexivity|].
  cbn[mkAppN map];rewrite ih by(simpl;rewrite length_app;simpl;lia).
  cbn[replaceApps];rewrite appHole_over by(simpl;rewrite length_app;simpl;lia);reflexivity.
Qed.
Theorem replaceApps_parameter_spine:forall f b n c us h args,f c us=Some h ->
  replaceApps f b n(mkAppN(EConst c us)(map(fun i=>EFVar i(ESort LZero))(seq b n)++args))=
  mkAppN h(map(replaceApps f b n)args).
Proof.
  intros f b n c us h args hh;rewrite mkAppN_append,replaceApps_indices.
  - rewrite(replaceApps_hit f b n _ h);[reflexivity|].
    unfold appHole;rewrite phApp_parameters;exact hh.
  - rewrite getAppArgs_apps;cbn[getAppArgs List.app];rewrite length_map,length_seq;lia.
Qed.
End ReplacementSpines.
Print Assumptions ReplacementSpines.replaceApps_parameter_spine.
