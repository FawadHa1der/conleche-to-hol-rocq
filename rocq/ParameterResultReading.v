(** Result expressions under simultaneous parameter substitution and
    actual field opening. These preserve original index arguments as
    values, before any quotient/propositional tuple packaging. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono CtorReturn FlatFieldTelescope ParameterReading ParameterSpines
  SpecializedTelescopeDomains ReplacementSpines CrestReading DeclaredCrestReading.
Import ListNotations.
Unset Implicit Arguments.
Module ParameterResultReading.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono ParameterSpines SpecializedTelescopeDomains.
Theorem opened_result:forall n e dep fvs opened,openPisAtFvars n e dep=Some(fvs,opened)->Scoped dep e->
  forall fs leaf,InductiveBlocks.stripPis n e=Some(fs,leaf)->readAt(dep+n)opened=closeN dep n leaf.
Proof.
  induction n;intros e dep fvs opened ho hs fs leaf ht;cbn[openPisAtFvars]in ho;cbn[InductiveBlocks.stripPis]in ht.
  - inversion ho;inversion ht;subst;rewrite Nat.add_0_r;reflexivity.
  - destruct e;try discriminate;destruct(openPisAtFvars n(instantiate1 e2(EFVar dep e1)0)(S dep))as[[vs z]|]eqn:hop;try discriminate.
    destruct(InductiveBlocks.stripPis n e2)as[[gs z']|]eqn:htp;try discriminate;inversion ho;inversion ht;subst.
    replace(dep+S n)with(S dep+n)by lia.
    rewrite(IHn _ _ _ _ hop(scoped_open_body dep e1 e2 hs)_ _(strip_instantiate n e2 gs leaf htp(EFVar dep e1)0)).
    apply closeN_open_binder.
    + exact(proj1(ParameterTelescopeReading.stripPis_bounds n e2 gs leaf htp dep 1 ltac:(destruct hs;simpl in *;lia)ltac:(destruct hs;simpl in *;lia))).
    + pose proof(proj2(ParameterTelescopeReading.stripPis_bounds n e2 gs leaf htp dep 1 ltac:(destruct hs;simpl in *;lia)ltac:(destruct hs;simpl in *;lia)));lia.
Qed.
Lemma close_args:forall e d k,getAppArgs(closeN d k e)=map(closeN d k)(getAppArgs e).
Proof.
  induction e;intros;cbn[closeN getAppArgs];try reflexivity;rewrite IHe1,map_app;reflexivity.
Qed.
Theorem opened_args:forall n e dep fvs opened,openPisAtFvars n e dep=Some(fvs,opened)->Scoped dep e->
  forall fs leaf,InductiveBlocks.stripPis n e=Some(fs,leaf)->forall np,
  map(readAt(dep+n))(skipn np(getAppArgs opened))=map(closeN dep n)(skipn np(getAppArgs leaf)).
Proof.
  intros n e dep fvs opened ho hs fs leaf ht np;rewrite <-!skipn_map.
  pose proof(opened_result _ _ _ _ _ ho hs _ _ ht)as he;unfold readAt in he;unfold readAt;rewrite <-!close_args,he;reflexivity.
Qed.
Lemma args_bounds:forall e d k,fvarRange e<=d->bvarBound e<=k->forall a,In a(getAppArgs e)->fvarRange a<=d /\ bvarBound a<=k.
Proof.
  induction e;intros d k hf hb a ha;cbn[getAppArgs]in ha;try contradiction.
  apply in_app_iff in ha as[ha|ha];[apply(IHe1 d k);simpl in *;try lia;exact ha|destruct ha as[<-|[]];simpl in *;split;lia].
Qed.
Lemma substituted_args:forall e name us,getAppFn e=EConst name us->forall args off,
  getAppArgs(substParams e args off)=map(fun a=>substParams a args off)(getAppArgs e).
Proof.
  intros e name us hh args off;rewrite <-(mkAppN_getApp e)at 1;rewrite substParams_apps,hh,substParams_const,
    ReplacementSpines.getAppArgs_apps;reflexivity.
Qed.
Theorem substituted_bounds:forall args e off dep,
  (forall a,In a args->Scoped dep a)->fvarRange e<=dep->bvarBound e<=off+length args->
  fvarRange(substParams e args off)<=dep /\ bvarBound(substParams e args off)<=off.
Proof.
  induction args;intros e off dep ha hf hb;[cbn[substParams];cbn[length]in hb;split;lia|].
  cbn[substParams];apply IHargs.
  - intros a' hi;apply ha;right;exact hi.
  - apply fvarRange_instantiate1_bound;[exact hf|exact(proj1(ha a(or_introl eq_refl)))].
  - pose proof(bvarBound_instantiate1 e a(off+length args)(proj2(ha a(or_introl eq_refl)))ltac:(cbn[length]in hb;lia));lia.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem substituted_result:forall args e off dep,
  (forall a,In a args->Scoped dep a)->fvarRange e<=dep->bvarBound e<=off+length args->
  forall prior rho,length prior=off->
  interp cval env phi(HoleMonotonicity.consList prior rho)(closeN dep off(substParams e args off))=
  interp cval env phi(HoleMonotonicity.consList prior
    (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt dep a))args)rho))(closeN dep(off+length args)e).
Proof.
  induction args as[|a args ih];intros e off dep ha hf hb prior rho hp.
  - cbn[substParams map HoleMonotonicity.consList length];rewrite Nat.add_0_r;reflexivity.
  - cbn[substParams];rewrite(ih(instantiate1 e a(off+length args))off dep).
    2:{ intros b hbi;apply ha;right;exact hbi. }
    2:{ apply fvarRange_instantiate1_bound;[exact hf|exact(proj1(ha a(or_introl eq_refl)))]. }
    2:{ pose proof(bvarBound_instantiate1 e a(off+length args)(proj2(ha a(or_introl eq_refl)))ltac:(cbn[length]in hb;lia));lia. }
    2:{ exact hp. }
    cbn[map HoleMonotonicity.consList length].
    rewrite !FlatFieldTelescope.consList_append.
    pose proof(ParameterTelescopeReading.instantiate_under_spine cval env phi e a dep
      (map(fun b=>interp cval env phi rho(readAt dep b))args++prior)rho hf
      ltac:(rewrite length_app,length_map;cbn[length]in hb;lia)(proj2(ha a(or_introl eq_refl))))as he.
    rewrite length_app,length_map,hp in he;replace(length args+off)with(off+length args)in he by lia.
    replace(off+S(length args))with(S(off+length args))by lia;exact he.
Qed.
Theorem declared_indices:forall args cty result n fs leaf dep fvs opened name us,
  (forall a,In a args->Scoped dep a)->fvarRange cty=0->bvarBound cty=0->
  InductiveBlocks.stripPis(length args+n)cty=Some(fs,leaf)->getAppFn leaf=EConst name us->
  instPisWith args cty=Some result->openPisAtFvars n result dep=Some(fvs,opened)->
  forall xs rho base,length xs=n->
  map(fun a=>interp cval env phi(HoleMonotonicity.consList xs rho)(readAt(dep+n)a))(skipn(length args)(getAppArgs opened))=
  map(interp cval env phi(HoleMonotonicity.consList xs
    (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt dep a))args)base)))
    (skipn(length args)(getAppArgs leaf)).
Proof.
  intros args cty result n fs leaf dep fvs opened name us ha hfree hbound ht hh hr ho xs rho base hx.
  destruct(instPisWith_strip args cty result n fs leaf ht hr)as[gs hg].
  assert(hres:Scoped dep result)by(apply(ConstructorCrestReading.instPisWith_scoped args cty result dep ha);[lia|exact hbound|exact hr]).
  rewrite <-(map_map (readAt(dep+n))(interp cval env phi(HoleMonotonicity.consList xs rho))(skipn(length args)(getAppArgs opened))).
  rewrite(opened_args n result dep fvs opened ho hres gs _ hg),
    (substituted_args leaf name us hh args n),skipn_map,!map_map.
  apply map_ext_in;intros a hai.
  assert(haall:In a(getAppArgs leaf)).
  { rewrite <-(firstn_skipn(length args)(getAppArgs leaf));apply in_or_app;right;exact hai. }
  destruct(ParameterTelescopeReading.stripPis_bounds(length args+n)cty fs leaf ht 0 0 ltac:(lia)ltac:(lia))as[hlf hlb].
  destruct(args_bounds leaf 0(length args+n)hlf ltac:(lia)a haall)as[hfa hba].
  rewrite(substituted_result args a n dep ha ltac:(lia)ltac:(lia)xs rho hx),DeclaredConstructorReading.closeN_no_free by lia.
  rewrite !FlatFieldTelescope.consList_append.
  apply(DeclaredConstructorReading.interp_range_ext cval env phi a(length args+n)hba);intros i hi.
  apply ConstructorReturnReading.consList_low;rewrite length_app,length_map;lia.
Qed.
End Reading.
End ParameterResultReading.
Print Assumptions ParameterResultReading.opened_args.
Print Assumptions ParameterResultReading.substituted_result.
Print Assumptions ParameterResultReading.declared_indices.
