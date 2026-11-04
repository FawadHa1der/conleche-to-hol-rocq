(** A constructor field appearing directly in its checked result indices
    remains the same bound field in the retained positivity result. This is
    a syntactic transport through both crest replacements and field opening;
    no injectivity of semantic type constructors is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping
  FlatPosMono FieldWalkFacts ParameterReading ParameterSpines ParameterResultReading CrestReading
  DeclaredCrestReading CrestResultReading ReplacementSpines NormalTelescopeDomains.
Import ListNotations.
Unset Implicit Arguments.
Module SingletonIndexTransport.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono ParameterSpines ConstructorFieldWalk.
Lemma open_append:forall n e dep fvs tail,openPisAtFvars n e dep=Some(fvs,tail)->
  forall k vs result,openPisAtFvars k tail(dep+n)=Some(vs,result)->
  openPisAtFvars(n+k)e dep=Some(fvs++vs,result).
Proof.
  induction n;intros e dep fvs tail ho k vs result hk.
  - cbn[openPisAtFvars]in ho;inversion ho;subst;rewrite Nat.add_0_r in hk;exact hk.
  - destruct e;cbn[openPisAtFvars]in ho;try discriminate.
    destruct(openPisAtFvars n(instantiate1 e2(EFVar dep e1)0)(S dep))as[[us rest]|]eqn:hh;try discriminate;
      inversion ho;subst fvs tail.
    cbn[Nat.add openPisAtFvars];rewrite(IHn _ _ _ _ hh k vs result);[reflexivity|].
    replace(S dep+n)with(dep+S n)by lia;exact hk.
Qed.
Lemma subst_below:forall args e n i,i<n->e=EBVar i->substParams e args n=EBVar i.
Proof.
  induction args;intros e n i hi he;subst e;[reflexivity|].
  cbn[substParams];apply IHargs;[exact hi|cbn[instantiate1]].
  assert(he:(i =? n+length args)=false)by(apply Nat.eqb_neq;lia).
  assert(hb:(n+length args <? i)=false)by(apply Nat.ltb_ge;lia);rewrite he,hb;reflexivity.
Qed.
Lemma image_below:forall names us ds holes n i,i<n->
  CrestResultReading.indexImage names us ds holes n(EBVar i)=EBVar i.
Proof. intros;unfold CrestResultReading.indexImage;rewrite subst_below with(i:=i)by auto;reflexivity. Qed.
Theorem checked_indices:forall np nf cty pfvs ptail fvs rest fs body,
  fvarRange cty=0->bvarBound cty=0->
  openPisAtFvars np cty 0=Some(pfvs,ptail)->openPisAtFvars nf ptail np=Some(fvs,rest)->
  InductiveBlocks.stripPis(np+nf)cty=Some(fs,body)->
  map(readAt(np+nf))(skipn np(getAppArgs rest))=skipn np(getAppArgs body).
Proof.
  intros np nf cty pfvs ptail fvs rest fs body hf hb hp ho ht.
  pose proof(open_append np cty 0 pfvs ptail hp nf fvs rest ho)as hall.
  pose proof(ParameterResultReading.opened_args(np+nf)cty 0(pfvs++fvs)rest hall ltac:(split;lia)fs body ht np)as he.
  cbn[Nat.add]in he;rewrite he;rewrite <-(map_id(skipn np(getAppArgs body)))at 2;apply map_ext_in;intros a ha.
  destruct(ParameterTelescopeReading.stripPis_bounds(np+nf)cty fs body ht 0 0 ltac:(lia)ltac:(lia))as[hbf hbb].
  apply DeclaredConstructorReading.closeN_no_free.
  assert(hai:In a(getAppArgs body))by(rewrite <-(firstn_skipn np(getAppArgs body));apply in_or_app;right;exact ha).
  pose proof(proj1(ParameterResultReading.args_bounds body 0(np+nf)hbf ltac:(lia)a hai));lia.
Qed.
Theorem retained_index:forall names us ds holes cty crest dep nf c m ty fs body ops env ctx prog kinds ads nds rest i,
  InductiveBlocks.findNameIdx names c=Some m->nth_error holes m=Some(EFVar(length ds+m)ty)->
  InductiveBlocks.stripPis(length ds+nf)cty=Some(fs,body)->getAppFn body=EConst c us->
  firstn(length ds)(getAppArgs body)=structPsAt nf(length ds)->nestCrest names us ds holes cty=Some crest->
  Scoped dep crest->FieldsD ops env ctx prog nf dep crest kinds ads nds rest->i<nf->
  In(EBVar i)(skipn(length ds)(getAppArgs body))->In(EBVar i)(map(readAt(dep+nf))(getAppArgs rest)).
Proof.
  intros names us ds holes cty crest dep nf c m ty fs body ops env ctx prog kinds ads nds rest i hm hh ht hhead hp hc hs hd hi hin.
  destruct(CrestResultReading.result_shape names us ds holes cty crest nf c m ty fs body hm hh ht hhead hp hc)as[gs hg].
  destruct(NormalTelescopeDomains.fieldsD_opened ops env ctx prog nf dep crest kinds ads nds rest hd)as[vs[ho hvs]].
  pose proof(ParameterResultReading.opened_args nf crest dep vs rest ho hs gs _ hg 0)as he;cbn[skipn]in he.
  rewrite ReplacementSpines.getAppArgs_apps in he;cbn[getAppArgs List.app]in he;rewrite he,map_map.
  apply in_map_iff;exists(EBVar i);split;[rewrite image_below by exact hi;reflexivity|exact hin].
Qed.
Theorem checked_to_retained:forall names us ds holes cty crest dep nf c m ty fs body ops env ctx prog kinds ads nds rest pfvs ptail fvs opened i,
  fvarRange cty=0->bvarBound cty=0->
  openPisAtFvars(length ds)cty 0=Some(pfvs,ptail)->openPisAtFvars nf ptail(length ds)=Some(fvs,opened)->
  InductiveBlocks.findNameIdx names c=Some m->nth_error holes m=Some(EFVar(length ds+m)ty)->
  InductiveBlocks.stripPis(length ds+nf)cty=Some(fs,body)->getAppFn body=EConst c us->
  firstn(length ds)(getAppArgs body)=structPsAt nf(length ds)->nestCrest names us ds holes cty=Some crest->
  Scoped dep crest->FieldsD ops env ctx prog nf dep crest kinds ads nds rest->i<nf->
  In(EBVar i)(map(readAt(length ds+nf))(skipn(length ds)(getAppArgs opened)))->
  In(EBVar i)(map(readAt(dep+nf))(getAppArgs rest)).
Proof.
  intros names us ds holes cty crest dep nf c m ty fs body ops env ctx prog kinds ads nds rest pfvs ptail fvs opened i
    hf hb hpf hof hm hh ht hhead hp hc hs hd hi hin.
  rewrite(checked_indices _ _ _ _ _ _ _ _ _ hf hb hpf hof ht)in hin.
  eapply retained_index;eauto.
Qed.
End SingletonIndexTransport.
Print Assumptions SingletonIndexTransport.checked_to_retained.
