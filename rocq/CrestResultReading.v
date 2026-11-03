(** Constructor result indices survive both canonical replacement stages
    and the field-opening walk as the original declared index values.
    This statement compares index vectors before their tuple encoding. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping FlatPosMono HoleMono CtorReturn FlatFieldTelescope ParameterReading ParameterSpines ParameterResultReading
  ReplacementSpines ReplacementReading FreeReplacementReading CrestReading CrestReturnFacts
  FormerReplacementReading DeclaredCrestReading ReplacementDomainReading.
Import ListNotations.
Unset Implicit Arguments.
Module CrestResultReading.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono ParameterSpines ReplacementSpines
  WholeApplicationReading FreeVariableReplacementReading ParameterResultReading.
Definition indexImage names us ds holes nf a:=replaceFVars(nestKeyMap ds holes)
  (replaceApps(nestCanonSub names us(length ds))0(length ds)(substParams a(nestPhs(length ds))nf)).
Theorem result_shape:forall names us ds holes cty crest nf c m ty fs body,
  InductiveBlocks.findNameIdx names c=Some m->nth_error holes m=Some(EFVar(length ds+m)ty)->
  InductiveBlocks.stripPis(length ds+nf)cty=Some(fs,body)->getAppFn body=EConst c us->
  firstn(length ds)(getAppArgs body)=structPsAt nf(length ds)->nestCrest names us ds holes cty=Some crest->
  exists gs,InductiveBlocks.stripPis nf crest=Some(gs,
    mkAppN(EFVar(length ds+m)ty)(map(indexImage names us ds holes nf)(skipn(length ds)(getAppArgs body)))).
Proof.
  intros names us ds holes cty crest nf c m ty fs body hm hhole ht hh hp hr.
  unfold nestCrest,nestCanonCrest in hr;destruct(instPisWith(nestPhs(length ds))cty)as[tail|]eqn:hi;try discriminate;inversion hr;subst crest.
  assert(hlen:length(nestPhs(length ds))=length ds)by(unfold nestPhs;rewrite length_map,length_seq;reflexivity).
  destruct(instPisWith_strip _ cty tail nf fs body ltac:(rewrite hlen;exact ht)hi)as[fields hfields].
  pose proof(CrestReturnFacts.stripPis_replaceApps nf tail fields _ hfields(nestCanonSub names us(length ds))0(length ds))as hc.
  rewrite(substituted_return c us(length ds)nf body hh hp),replaceApps_parameter_spine with(h:=EFVar(length ds+m)(ESort LZero))in hc.
  2:{ unfold nestCanonSub;rewrite CrestReturnFacts.levelListEq_refl,hm;reflexivity. }
  pose proof(CrestReturnFacts.stripPis_replaceFVars nf _ _ _ hc(nestKeyMap ds holes))as hk.
  rewrite CrestReturnFacts.replaceFVars_apps in hk;cbn[replaceFVars]in hk.
  assert(hmap:nestKeyMap ds holes(length ds+m)=Some(EFVar(length ds+m)ty)).
  { unfold nestKeyMap;assert(hb:(length ds+m <? length ds)=false)by(apply Nat.ltb_ge;lia);rewrite hb;replace(length ds+m-length ds)with m by lia;exact hhole. }
  rewrite hmap,!map_map in hk;eexists;exact hk.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem image_read:forall names us ds holes dt target,
  length names=length holes->FormerReplacementReading.FormerApplications cval env phi names us ds holes dt target->
  (forall h,In h(ds++holes)->bvarBound h=0)->forall a nf,
  fvarRange a=0->bvarBound a<=length ds+nf->forall xs base,length xs=nf->
  interp cval env phi(HoleMonotonicity.consList xs target)(closeN dt nf(indexImage names us ds holes nf a))=
  interp cval env phi(HoleMonotonicity.consList xs
    (HoleMonotonicity.consList(map(fun p=>interp cval env phi target(readAt dt p))ds)base))a.
Proof.
  intros names us ds holes dt target hl happ hc a nf haf hab xs base hx.
  set(source:=imageFrame cval env phi dt target(ds++holes)).
  assert(hph:length(nestPhs(length ds))=length ds)by(unfold nestPhs;rewrite length_map,length_seq;reflexivity).
  assert(hargs:forall p,In p(nestPhs(length ds))->Scoped(length(ds++holes))p).
  { apply ConstructorCrestReading.nestPhs_scoped;rewrite length_app;lia. }
  destruct(substituted_bounds(nestPhs(length ds))a nf(length(ds++holes))hargs ltac:(lia)ltac:(rewrite hph;lia))as[hsf hsb].
  assert(hcanon:forall c levels h,nestCanonSub names us(length ds)c levels=Some h->bvarBound h=0 /\ fvarRange h<=length(ds++holes)).
  { intros c levels h hh;destruct(ConstructorCrestReading.canonSub_bounds names us(length ds)c levels h hh);split;[assumption|rewrite length_app;lia]. }
  assert(himage:ImageLaw cval env phi(nestCanonSub names us(length ds))0(length ds)(length(ds++holes))source).
  { apply FormerReplacementReading.formerApplications_imageLaw;assumption. }
  unfold indexImage;transitivity(interp cval env phi(HoleMonotonicity.consList xs source)
    (closeN(length(ds++holes))nf(replaceApps(nestCanonSub names us(length ds))0(length ds)(substParams a(nestPhs(length ds))nf)))).
  - apply(replaceFVars_read cval env phi(nestKeyMap ds holes)(length(ds++holes))dt source target).
    + intros i h hh;apply hc;eapply nth_error_In;rewrite <-keyMap_append;exact hh.
    + apply keyMap_imageLaw.
    + apply ConstructorCrestReading.replaceApps_fvarRange;[intros;exact(proj2(hcanon _ _ _ H))|exact hsf].
    + pose proof(ConstructorCrestReading.replaceApps_bvarBound _ 0(length ds)(fun c levels h hh=>proj1(hcanon c levels h hh))
        (substParams a(nestPhs(length ds))nf));lia.
    + rewrite <-hx;apply ReplacementDomainReading.shift_consList.
    + rewrite <-hx;apply ReplacementDomainReading.shift_consList.
    + intros i hi;apply ConstructorReturnReading.consList_low;lia.
  - rewrite(replaceApps_read cval env phi _ 0(length ds)_ source(fun c levels h hh=>proj1(hcanon c levels h hh))himage _ nf _
      ltac:(rewrite <-hx;apply ReplacementDomainReading.shift_consList)).
    pose proof(substituted_result cval env phi(nestPhs(length ds))a nf(length(ds++holes))hargs ltac:(lia)ltac:(rewrite hph;lia)xs source hx)as he.
    rewrite he,DeclaredConstructorReading.closeN_no_free by exact haf.
    rewrite DeclaredConstructorReading.nestPhs_values;unfold source;rewrite FormerReplacementReading.placeholderValues_images.
    rewrite !FlatFieldTelescope.consList_append.
    apply(DeclaredConstructorReading.interp_range_ext cval env phi a(length ds+nf)hab);intros i hi.
    apply ConstructorReturnReading.consList_low;rewrite length_app,length_map;lia.
Qed.
Theorem opened_indices:forall names us ds holes cty crest dep target nf c m ty fs body fvs result,
  length names=length holes->FormerReplacementReading.FormerApplications cval env phi names us ds holes dep target->
  (forall h,In h(ds++holes)->bvarBound h=0)->fvarRange cty=0->bvarBound cty=0->
  InductiveBlocks.findNameIdx names c=Some m->nth_error holes m=Some(EFVar(length ds+m)ty)->
  InductiveBlocks.stripPis(length ds+nf)cty=Some(fs,body)->getAppFn body=EConst c us->
  firstn(length ds)(getAppArgs body)=structPsAt nf(length ds)->nestCrest names us ds holes cty=Some crest->
  Scoped dep crest->openPisAtFvars nf crest dep=Some(fvs,result)->forall xs base,length xs=nf->
  map(fun a=>interp cval env phi(HoleMonotonicity.consList xs target)(readAt(dep+nf)a))(getAppArgs result)=
  map(interp cval env phi(HoleMonotonicity.consList xs
    (HoleMonotonicity.consList(map(fun p=>interp cval env phi target(readAt dep p))ds)base)))(skipn(length ds)(getAppArgs body)).
Proof.
  intros names us ds holes cty crest dep target nf c m ty fs body fvs result hl happ hc hfree hbound hm hhole ht hh hp hr hs ho xs base hx.
  destruct(result_shape names us ds holes cty crest nf c m ty fs body hm hhole ht hh hp hr)as[gs hg].
  pose proof(opened_args nf crest dep fvs result ho hs gs _ hg 0)as he;cbn[skipn]in he.
  rewrite ReplacementSpines.getAppArgs_apps in he;cbn[getAppArgs List.app]in he.
  rewrite <-(map_map(readAt(dep+nf))(interp cval env phi(HoleMonotonicity.consList xs target))(getAppArgs result)),he,!map_map.
  apply map_ext_in;intros a ha;apply(image_read names us ds holes dep target hl happ hc a nf).
  - destruct(ParameterTelescopeReading.stripPis_bounds(length ds+nf)cty fs body ht 0 0 ltac:(lia)ltac:(lia))as[hbf hbb].
    assert(hai:In a(getAppArgs body))by(rewrite <-(firstn_skipn(length ds)(getAppArgs body));apply in_or_app;right;exact ha).
    destruct(args_bounds body 0(length ds+nf)hbf ltac:(lia)a hai);lia.
  - destruct(ParameterTelescopeReading.stripPis_bounds(length ds+nf)cty fs body ht 0 0 ltac:(lia)ltac:(lia))as[hbf hbb].
    assert(hai:In a(getAppArgs body))by(rewrite <-(firstn_skipn(length ds)(getAppArgs body));apply in_or_app;right;exact ha).
    exact(proj2(args_bounds body 0(length ds+nf)hbf ltac:(lia)a hai)).
  - exact hx.
Qed.
End Reading.
End CrestResultReading.
Print Assumptions CrestResultReading.opened_indices.
