(** The original residue guard determines the member head and index count
    after actual canonical rewriting and the executed field-opening walk. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity FieldWalkFacts
  ParameterReading ParameterSpines ReplacementSpines FreeReplacementReading.
Import ListNotations.
Unset Implicit Arguments.
Module CrestReturnFacts.
Import BlockInstallation BlockPositivity ConstructorFieldWalk ParameterSpines ReplacementSpines.
Module B:=InductiveBlocks.
Lemma levelListEq_refl:forall us,B.levelListEq us us=true.
Proof. induction us;simpl;[reflexivity|rewrite Level_eqb_refl,IHus;reflexivity]. Qed.
Lemma stripPis_replaceApps:forall n e fs body,B.stripPis n e=Some(fs,body)->forall f b np,
  B.stripPis n(replaceApps f b np e)=Some(map(replaceApps f b np)fs,replaceApps f b np body).
Proof.
  induction n;intros e fs body hs f b np;cbn[B.stripPis]in hs.
  - inversion hs;reflexivity.
  - destruct e;try discriminate;destruct(B.stripPis n e2)as[[ads z]|]eqn:hz;try discriminate;inversion hs;subst.
    cbn[replaceApps B.stripPis];rewrite(IHn e2 ads body hz);reflexivity.
Qed.
Lemma stripPis_replaceFVars:forall n e fs body,B.stripPis n e=Some(fs,body)->forall f,
  B.stripPis n(replaceFVars f e)=Some(map(replaceFVars f)fs,replaceFVars f body).
Proof.
  induction n;intros e fs body hs f;cbn[B.stripPis]in hs.
  - inversion hs;reflexivity.
  - destruct e;try discriminate;destruct(B.stripPis n e2)as[[ads z]|]eqn:hz;try discriminate;inversion hs;subst.
    cbn[replaceFVars B.stripPis];rewrite(IHn e2 ads body hz);reflexivity.
Qed.
Lemma replaceFVars_apps:forall xs e f,replaceFVars f(mkAppN e xs)=mkAppN(replaceFVars f e)(map(replaceFVars f)xs).
Proof. induction xs;intros;simpl;[reflexivity|apply IHxs]. Qed.
Lemma instantiate_return:forall e i ty,getAppFn e=EFVar i ty->forall a k,
  getAppFn(instantiate1 e a k)=EFVar i ty /\ length(getAppArgs(instantiate1 e a k))=length(getAppArgs e).
Proof.
  intros e i ty hh a k;rewrite <-(mkAppN_getApp e)at 1 2;rewrite !instantiate1_apps,hh.
  cbn[instantiate1];rewrite getAppFn_apps,getAppArgs_apps;cbn[getAppFn getAppArgs List.app];rewrite length_map;auto.
Qed.
Theorem fieldsD_return:forall ops env ctx prog n dep crest kinds ads nds rest,
  FieldsD ops env ctx prog n dep crest kinds ads nds rest ->forall fs body i ty ni,
  B.stripPis n crest=Some(fs,body)->getAppFn body=EFVar i ty->length(getAppArgs body)=ni ->
  getAppFn rest=EFVar i ty /\ length(getAppArgs rest)=ni.
Proof.
  intros ops env ctx prog n dep crest kinds ads nds rest hd;induction hd;intros fs body i ty ni hs hh hl.
  - cbn[B.stripPis]in hs;inversion hs;subst;auto.
  - cbn[B.stripPis]in hs;destruct(B.stripPis n b)as[[gs z]|]eqn:hz;try discriminate;inversion hs;subst fs z.
    destruct(ParameterTelescopeReading.stripPis_instantiate1 n b gs body hz(EFVar dep a)0)as[ds hd0];cbn[Nat.add]in hd0.
    destruct(instantiate_return body i ty hh(EFVar dep a)n)as[hh0 hl0].
    eapply IHhd;[exact hd0|exact hh0|rewrite hl0;exact hl].
Qed.
Theorem nestCrest_return:forall names us ds holes cty crest np nf ni c m ty fs body,
  length ds=np->B.findNameIdx names c=Some m->nth_error holes m=Some(EFVar(np+m)ty) ->
  B.stripPis(np+nf)cty=Some(fs,body)->getAppFn body=EConst c us ->
  firstn np(getAppArgs body)=structPsAt nf np->length(getAppArgs body)=np+ni ->
  nestCrest names us ds holes cty=Some crest ->
  exists gs result,B.stripPis nf crest=Some(gs,result) /\
    getAppFn result=EFVar(np+m)ty /\ length(getAppArgs result)=ni.
Proof.
  intros names us ds holes cty crest np nf ni c m ty fs body hnp hm hhole hs hh hp hl hr.
  unfold nestCrest,nestCanonCrest in hr;rewrite hnp in hr.
  destruct(instPisWith(nestPhs np)cty)as[tail|]eqn:ht;try discriminate;inversion hr;subst crest.
  assert(hlen:length(nestPhs np)=np)by(unfold nestPhs;rewrite length_map,length_seq;reflexivity).
  destruct(instPisWith_strip(nestPhs np)cty tail nf fs body ltac:(rewrite hlen;exact hs)ht)as[fields hfields].
  pose proof(stripPis_replaceApps nf tail fields _ hfields(nestCanonSub names us np)0 np)as hcanon.
  rewrite(substituted_return c us np nf body hh hp),replaceApps_parameter_spine with(h:=EFVar(np+m)(ESort LZero))in hcanon.
  2:{ unfold nestCanonSub;rewrite levelListEq_refl,hm;reflexivity. }
  pose proof(stripPis_replaceFVars nf _ _ _ hcanon(nestKeyMap ds holes))as hkey.
  rewrite replaceFVars_apps in hkey;cbn[replaceFVars]in hkey.
  assert(hmap:nestKeyMap ds holes(np+m)=Some(EFVar(np+m)ty)).
  { unfold nestKeyMap;rewrite hnp;assert(hb:(np+m <? np)=false)by(apply Nat.ltb_ge;lia);rewrite hb;replace(np+m-np)with m by lia;exact hhole. }
  rewrite hmap in hkey;eexists;eexists;split;[exact hkey|].
  rewrite getAppFn_apps,getAppArgs_apps;cbn[getAppFn getAppArgs List.app];rewrite !length_map,length_skipn;split;[reflexivity|lia].
Qed.
Theorem nestCrest_fields_return:forall ops env ctx prog names us ds holes cty crest np k nf ni c m ty fs body kinds ads nds rest,
  length ds=np->B.findNameIdx names c=Some m->nth_error holes m=Some(EFVar(np+m)ty) ->
  B.stripPis(np+nf)cty=Some(fs,body)->getAppFn body=EConst c us ->
  firstn np(getAppArgs body)=structPsAt nf np->length(getAppArgs body)=np+ni ->
  nestCrest names us ds holes cty=Some crest ->
  FieldsD ops env ctx prog nf(np+k)crest kinds ads nds rest ->
  getAppFn rest=EFVar(np+m)ty /\ length(getAppArgs rest)=ni.
Proof.
  intros ops env ctx prog names us ds holes cty crest np k nf ni c m ty fs body kinds ads nds rest hn hm hh hs hhead hp hl hr hd.
  destruct(nestCrest_return names us ds holes cty crest np nf ni c m ty fs body hn hm hh hs hhead hp hl hr)as[gs[result[hgs[hret hlen]]]].
  eapply fieldsD_return;eauto.
Qed.
End CrestReturnFacts.
Print Assumptions CrestReturnFacts.nestCrest_fields_return.
