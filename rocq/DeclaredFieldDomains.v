(** Actual nestCrest transformations preserve the original declared field
    domains after parameter specialization. This is a domain-by-domain
    theorem, so normalized constructor fields can be connected to minors
    without assuming injectivity of dependent function interpretations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping FlatPosMono HoleMono CtorReturn ReplacementReading FreeReplacementReading CrestReading
  CrestReturnFacts FormerReplacementReading ParameterReading DeclaredCrestReading SpecializedTelescopeDomains
  SpecializedTelescopeReading ReplacementDomainReading.
Import ListNotations.
Unset Implicit Arguments.
Module DeclaredFieldDomains.
Import BlockInstallation BlockPositivity OpenTyping WholeApplicationReading FreeVariableReplacementReading
  SpecializedTelescopeDomains SpecializedTelescopeReading ReplacementDomainReading.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem crest:forall names us ds holes cty out dt target,
  length names=length holes->FormerReplacementReading.FormerApplications cval env phi names us ds holes dt target->
  (forall h,In h(ds++holes)->bvarBound h=0)->fvarRange cty=0->bvarBound cty=0->
  forall pds body n fs leaf,
  InductiveBlocks.stripPis(length ds)cty=Some(pds,body)->InductiveBlocks.stripPis n body=Some(fs,leaf)->
  nestCrest names us ds holes cty=Some out->forall base,
  exists cs tail,InductiveBlocks.stripPis n out=Some(cs,tail) /\
    Reads cval env phi(HoleMonotonicity.consList(map(fun a=>interp cval env phi target(readAt dt a))ds)base)target
      fs(closeFields dt 0 cs).
Proof.
  intros names us ds holes cty out dt target hl happ hc hfree hbound pds body n fs leaf hp hf hcrest base.
  unfold nestCrest,nestCanonCrest in hcrest.
  destruct(instPisWith(nestPhs(length ds))cty)as[result|]eqn:hr;try discriminate;inversion hcrest;subst out.
  assert(hph:length(nestPhs(length ds))=length ds)by(unfold nestPhs;rewrite length_map,length_seq;reflexivity).
  assert(hps:InductiveBlocks.stripPis(length(nestPhs(length ds)))cty=Some(pds,body))by(rewrite hph;exact hp).
  destruct(specialized_strip _ cty result pds body n fs leaf hps hf hr)as[gs[rest hg]].
  exists(map(replaceFVars(nestKeyMap ds holes))(map(replaceApps(nestCanonSub names us(length ds))0(length ds))gs)),
    (replaceFVars(nestKeyMap ds holes)(replaceApps(nestCanonSub names us(length ds))0(length ds)rest));split.
  - apply CrestReturnFacts.stripPis_replaceFVars;apply CrestReturnFacts.stripPis_replaceApps;exact hg.
  - set(source:=imageFrame cval env phi dt target(ds++holes)).
    assert(hargs:forall a,In a(nestPhs(length ds))->FlatPositivityMono.Scoped(length(ds++holes))a).
    { apply ConstructorCrestReading.nestPhs_scoped;rewrite length_app;lia. }
    pose proof(specialized_read cval env phi(nestPhs(length ds))cty result pds body n fs leaf gs rest(length(ds++holes))
      hargs ltac:(split;lia)hps hf hr hg source)as hspec.
    destruct(ParameterTelescopeReading.stripPis_bounds(length ds)cty pds body hp 0 0 ltac:(lia)ltac:(lia))as[hbf hbb].
    assert(hfs:RawScoped 0(length ds)fs)by(apply(strip_scoped n body fs leaf hf);lia).
    rewrite hph,closeFields_no_free in hspec by exact hfs.
    rewrite DeclaredConstructorReading.nestPhs_values in hspec.
    unfold source in hspec;rewrite FormerReplacementReading.placeholderValues_images in hspec;fold source in hspec.
    assert(hinitial:Reads cval env phi
      (HoleMonotonicity.consList(map(fun a=>interp cval env phi target(readAt dt a))ds)base)source fs(closeFields(length(ds++holes))0 gs)).
    { eapply reads_trans;[|exact hspec];apply(bounded_read_base cval env phi fs(length ds)hfs);rewrite length_map;reflexivity. }
    assert(hcanon:forall c levels h,nestCanonSub names us(length ds)c levels=Some h->bvarBound h=0 /\ fvarRange h<=length(ds++holes)).
    { intros c levels h hh;destruct(ConstructorCrestReading.canonSub_bounds names us(length ds)c levels h hh);split;[assumption|rewrite length_app;lia]. }
    assert(himage:ImageLaw cval env phi(nestCanonSub names us(length ds))0(length ds)(length(ds++holes))source).
    { apply FormerReplacementReading.formerApplications_imageLaw;assumption. }
    assert(happs:Reads cval env phi source source(closeFields(length(ds++holes))0 gs)
      (closeFields(length(ds++holes))0(map(replaceApps(nestCanonSub names us(length ds))0(length ds))gs))).
    { exact(apps_domains cval env phi gs _ 0 _ _ _ source(fun c levels h hh=>proj1(hcanon c levels h hh))himage[]eq_refl). }
    eapply reads_trans;[exact hinitial|];eapply reads_trans;[exact happs|].
    assert(hresult:FlatPositivityMono.Scoped(length(ds++holes))result).
    { apply(ConstructorCrestReading.instPisWith_scoped _ cty result _ hargs);[lia|exact hbound|exact hr]. }
    exact(free_domains cval env phi(map(replaceApps(nestCanonSub names us(length ds))0(length ds))gs)(length(ds++holes))0
      (raw_apps gs _ 0 (strip_scoped n result gs rest hg _ 0(proj1 hresult)ltac:(destruct hresult;lia))_ 0(length ds)hcanon)
      (nestKeyMap ds holes)dt source target
      ltac:(intros i h hh;apply hc;eapply nth_error_In;rewrite <-keyMap_append;exact hh)
      (keyMap_imageLaw cval env phi ds holes dt target)[]eq_refl).
Qed.
End Reading.
End DeclaredFieldDomains.
Print Assumptions DeclaredFieldDomains.crest.
