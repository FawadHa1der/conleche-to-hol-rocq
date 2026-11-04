(** Actual checked constructor groups are assigned in consSumCtors order.
    Every membership proof is derived from its executed constructor check,
    extracted positivity datum and source semantic invariants. Previously
    installed members and constructors are preserved by frozen readings.
    Normalization is used only through actual source-framed reductions;
    no uncontextualized WhnfTypeReading premise is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleAcc HoleFrame
  FlatTeleAcc FlatBlockAccess CtorDataExtraction CtorCheckFacts FlatConstructorInstall
  CurriedConstructorInstall CurriedValueTransfer FormerReplacementReading FormerCheckFacts ConstructorGroupFacts
  EnvironmentGrowth GrowingReading SourceCurriedConstructor SourceFramedReading SourceClaims.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructorGroup.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Definition FreshList env(cs:list(ConstantVal*nat)):=NoDup(map(fun a=>cv_name(fst a))cs) /\
  forall cv nf,In(cv,nf)cs->Env_find env(cv_name cv)=None.
Lemma fresh_tail:forall env cv nf cs np,FreshList env((cv,nf)::cs)->
  FreshList(mkEnv(CICtor cv np nf::env_consts env)(env_tables env))cs.
Proof.
  intros env cv nf cs np[hn hf];apply NoDup_cons_iff in hn as[ha hn];change(~In(cv_name cv)(map(fun a:ConstantVal*nat=>cv_name(fst a))cs))in ha;split;[exact hn|].
  intros c f hc;assert(hne:Name_eqb(cv_name cv)(cv_name c)=false).
  { apply Name_eqb_neq;intro he;apply ha;rewrite he;apply in_map with(f:=fun a:ConstantVal*nat=>cv_name(fst a))in hc;exact hc. }
  change((if Name_eqb(cv_name cv)(cv_name c)then Some(CICtor cv np nf)else Env_find env(cv_name c))=None);rewrite hne;apply(hf c f);right;exact hc.
Qed.
Section Group.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ops:CheckerOps)(ctx:NestCtx)(isorts:nat->Level)
  (ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (p:InductiveBlocks.BlockShape)(cvs:list ConstantVal)(find:Name->option ConstantInfo)(holes:list Expr)
  (env0:Env)(cvTa:ConstantVal)(c:Name)(m:nat)(prop large:bool)
  (cs:list(ConstantVal*nat))(sorts:list(list Level))(outs:list(list NestFieldKind*Expr)).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun q=>Level_eval phi(isorts q)).
Local Abbreviation pds cv:=(FormerCheckFacts.parameters(ctxNumParams ctx)cv).
Hypothesis context_run:blockNestCtx p cvs find=ret(ctx,holes).
Hypothesis member:InductiveBlocks.findNameIdx(ctxNames ctx)c=Some m.
Hypothesis accepted:checkSumCtors ops env0 env c(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)prop large cvTa cs=ret(cs,sorts).
Hypothesis matches:ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env ctx holes)cs outs(data m).
Hypothesis levels:forall cv nf,In(cv,nf)cs->cv_lparams cv=ctxLps ctx.
Hypothesis unique:Name_nodup(map(fun a=>cv_name(fst a))cs)=true.
Hypothesis closed_type_sound:forall cv,checkConstantVal ops env cv=ret tt->forall phi rho,
  WellDenoted cval env phi rho(cv_type cv) /\ IsTy(interp cval env phi rho(cv_type cv)).
Hypothesis normal:forall phi dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf.
Hypothesis checked:forall q,q<k->forall z,In z(data q)->FlatBlockAccessibility.DatumChecked ops env ctx z.
Hypothesis former_arity:forall q name,nth_error(ctxNames ctx)q=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids q).
Hypothesis annotated:forall cv nf,In(cv,nf)cs->forall phi xs,HoleMonotonicity.SpineFit cval env phi base(pds cv)xs->forall q,q<k->forall z,In z(data q)->
  SourceFramedReading.On env model phi(MemberHoleFrames.accRel C M H cval env phi(w phi)k(u phi)ids(HoleMonotonicity.consList xs base))(hiAt ctx 0)(FlatBlockAccessibility.datumCrest z).
Hypothesis sized:forall cv nf,In(cv,nf)cs->forall phi xs,HoleMonotonicity.SpineFit cval env phi base(pds cv)xs->forall q,q<k->forall z,In z(data q)->
  FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi(w phi)(MemberHoleFrames.accRel C M H cval env phi(w phi)k(u phi)ids(HoleMonotonicity.consList xs base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs z)).
Hypothesis former_apps:forall cv nf,In(cv,nf)cs->forall phi xs,HoleMonotonicity.SpineFit cval env phi base(pds cv)xs->
  FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)
    (CurriedConstructorInstallation.frameAt C M H cval env phi ctx(w phi)(u phi)ids data(HoleMonotonicity.consList xs base)).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Definition value j cv phi:=CurriedConstructorInstallation.curried C M H cval env phi ctx(w phi)(u phi)ids data base(pds cv)m j.
Lemma member_bound:m<k.
Proof. apply InductiveBlocks.findNameIdx_sound in member;apply nth_error_Some;rewrite member;discriminate. Qed.
Lemma constructor_bound:forall j cv nf,nth_error cs j=Some(cv,nf)->j<length(FlatBlockAccessibility.fields ctx data m).
Proof.
  intros j cv nf hj;destruct(ConstructorDataExtraction.triple_lengths _ _ _ _ _ _ _ matches)as[h1 h2].
  unfold FlatBlockAccessibility.fields;rewrite length_map,<-h2,<-h1;apply nth_error_Some;rewrite hj;discriminate.
Qed.
Lemma run:forall j cv nf,nth_error cs j=Some(cv,nf)->exists us,
  checkSumCtor ops env0 env c(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)prop large cv nf cvTa=ret(cv,us).
Proof.
  intros j cv nf hj;destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ accepted)j cv nf hj)as[us[hu hc]];exists us;exact hc.
Qed.
Lemma constant_checked:forall j cv nf,nth_error cs j=Some(cv,nf)->checkConstantVal ops env cv=ret tt.
Proof.
  intros j cv nf hj;destruct(run j cv nf hj)as[us hc];exact(proj1(proj2(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc))).
Qed.
Lemma value_congr:forall j cv nf,nth_error cs j=Some(cv,nf)->forall phi phi',(forall n,phi n=phi' n)->value j cv phi=value j cv phi'.
Proof.
  intros j cv nf hj phi phi' he;exact(CurriedValueTransfer.constructor_phi_congr C M H cval env ctx(ctxSort ctx)isorts ids data base(pds cv)
    (@em_cval_congr V ST env model)phi phi' he m j member_bound(constructor_bound j cv nf hj)).
Qed.
Lemma value_mem:forall j cv nf,nth_error cs j=Some(cv,nf)->forall phi rho,value j cv phi ∈ˢ interp cval env phi rho(cv_type cv).
Proof.
  intros j cv nf hj phi rho;destruct(run j cv nf hj)as[us hc].
  destruct(ConstructorDataExtraction.triple_nth _ _ _ _ _ _ _ matches j(cv,nf)hj)as[out[d[ho[hd hmatch]]]].
  pose proof(nth_error_In cs j hj)as hin;pose proof(constant_checked j cv nf hj)as hcheck.
  pose proof(SourceCurriedConstructor.accepted_curried_constructor C M H env model phi ctx(w phi)(u phi)ids data ops
    (normal phi)checked former_arity OccChoice TupleExt TreeMeta p cvs find holes context_run
    env0 cv nf cvTa c m j(ctxSort ctx)prop large cv us out d(pds cv)(ConstructorGroupFacts.parameterBody(ctxNumParams ctx)cv)base
    (levels cv nf hin)member hd hc hmatch(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc)
    (proj1(closed_type_sound cv hcheck phi base))(annotated cv nf hin phi)(sized cv nf hin phi)(former_apps cv nf hin phi))as hv.
  destruct(checkConstantVal_inv ops env cv hcheck)as[h1[h2[h3[hbound rest]]]].
  rewrite(interp_closed cval env phi(cv_type cv)base rho hbound)in hv;exact hv.
Qed.
Definition install_one env'(model':EnvModel env')
  (growth:EnvironmentGrowth.Grows env cval env'(em_cval model'))j cv nf(hj:nth_error cs j=Some(cv,nf))
  (fresh:Env_find env'(cv_name cv)=None):EnvModel(mkEnv(CICtor cv(ctxNumParams ctx)nf::env_consts env')(env_tables env')).
Proof.
  apply(extend_EnvModel_general env' model'(CICtor cv(ctxNumParams ctx)nf)(value j cv)fresh).
  - exact(value_congr j cv nf hj).
  - intros phi rho;change(WellDenoted(em_cval model')env' phi rho(cv_type cv) /\
      IsTy(interp(em_cval model')env' phi rho(cv_type cv)) /\ value j cv phi ∈ˢ interp(em_cval model')env' phi rho(cv_type cv)).
    destruct(closed_type_sound cv(constant_checked j cv nf hj)phi rho)as[hw ht].
    destruct(GrowingReading.typed env cval env'(em_cval model')growth phi(cv_type cv)rho hw)as[he hw'];
      split;[exact hw'|rewrite he;split;[exact ht|exact(value_mem j cv nf hj phi rho)]].
  - intros v hv;discriminate.
  - intro he;change(cv_name cv=falseName)in he;exfalso.
    pose proof(proj1(proj2(checkConstantVal_inv ops env cv(constant_checked j cv nf hj))))as hr;rewrite he in hr;vm_compute in hr;discriminate.
  - intro he;change(cv_name cv=emptyName)in he;exfalso.
    pose proof(proj1(proj2(checkConstantVal_inv ops env cv(constant_checked j cv nf hj))))as hr;rewrite he in hr;vm_compute in hr;discriminate.
  - intro he;change(cv_name cv=eqName)in he;exfalso.
    pose proof(proj1(proj2(checkConstantVal_inv ops env cv(constant_checked j cv nf hj))))as hr;rewrite he in hr;vm_compute in hr;discriminate.
Defined.
Definition GroupResult env'(model':EnvModel env')j rest:=
  {out:EnvModel(InductiveBlocks.consSumCtors(ctxNumParams ctx)rest env') &
    EnvironmentGrowth.Grows env'(em_cval model')(InductiveBlocks.consSumCtors(ctxNumParams ctx)rest env')(em_cval out) /\
    forall l cv nf,nth_error rest l=Some(cv,nf)->
      Env_find(InductiveBlocks.consSumCtors(ctxNumParams ctx)rest env')(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf) /\
      forall phi,em_cval out(cv_name cv)phi=value(j+l)cv phi}.
Definition install_tail:forall rest j env'(model':EnvModel env'),
  EnvironmentGrowth.Grows env cval env'(em_cval model')->FreshList env' rest->
  (forall l cv nf,nth_error rest l=Some(cv,nf)->nth_error cs(j+l)=Some(cv,nf))->GroupResult env' model' j rest.
Proof.
  induction rest as[|[cv nf]rest ih];intros j env' model' hg hf hp.
  - exists model';split;[constructor|intros[|l]cv nf hl;discriminate].
  - assert(hj:nth_error cs j=Some(cv,nf))by(replace j with(j+0)by lia;apply(hp 0 cv nf);reflexivity).
    assert(hfresh:Env_find env'(cv_name cv)=None)by(apply(proj2 hf cv nf);left;reflexivity).
    set(next:=install_one env' model' hg j cv nf hj hfresh).
    assert(hstep:EnvironmentGrowth.Grows env'(em_cval model')
      (mkEnv(CICtor cv(ctxNumParams ctx)nf::env_consts env')(env_tables env'))(em_cval next)).
    { apply EnvironmentGrowth.grows_step;[constructor|exact hfresh]. }
    assert(hrest:forall l c f,nth_error rest l=Some(c,f)->nth_error cs(S j+l)=Some(c,f)).
    { intros l c0 f hl;replace(S j+l)with(j+S l)by lia;apply(hp(S l)c0 f);exact hl. }
    destruct(ih(S j)_ next(EnvironmentGrowth.grows_trans hg hstep)(fresh_tail env' cv nf rest _ hf)hrest)as[out[ho hs]].
    exists out;split;[exact(EnvironmentGrowth.grows_trans hstep ho)|].
    intros[|l]c0 f0 hc.
    + cbn[nth_error]in hc;inversion hc;subst c0 f0;replace(j+0)with j by lia.
      assert(hhead:Env_find(mkEnv(CICtor cv(ctxNumParams ctx)nf::env_consts env')(env_tables env'))(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf)).
      { change((if Name_eqb(cv_name cv)(cv_name cv)then Some(CICtor cv(ctxNumParams ctx)nf)else Env_find env'(cv_name cv))=Some(CICtor cv(ctxNumParams ctx)nf));rewrite Name_eqb_refl;reflexivity. }
      destruct(EnvironmentGrowth.grows_find_value ho(cv_name cv)hhead)as[hn he];split;[exact hn|].
      intro phi;change(em_cval out(cv_name cv)phi=value j cv phi);rewrite(he phi).
      change(extend_cval(em_cval model')(cv_name cv)(value j cv)(cv_name cv)phi=value j cv phi);unfold extend_cval;rewrite Name_eqb_refl;reflexivity.
    + replace(j+S l)with(S j+l)by lia;exact(hs l c0 f0 hc).
Defined.
Lemma freshness:FreshList env cs.
Proof.
  split;[apply FormerCheckFacts.name_nodup_true;exact unique|].
  intros cv nf hc;apply In_nth_error in hc as[j hj];exact(proj1(checkConstantVal_inv ops env cv(constant_checked j cv nf hj))).
Qed.
Definition installed:GroupResult env model 0 cs.
Proof. apply(install_tail cs 0 env model);[constructor|exact freshness|intros;assumption]. Defined.
End Group.
End SourceConstructorGroup.
Print Assumptions SourceConstructorGroup.installed.
