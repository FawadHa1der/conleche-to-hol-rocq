(** The same model of a successful Fast input interprets the original terms
    of all parsed declarations with bodies, including erased ones. Every
    checked prefix can also use its own recursors in that model. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend
  Frontend ExportC ExportLocated ExportFastDriver BlockInstall HoleAcc CoreKnot CoreReduction NatWfChecks
  SourceCheckDecl SourcePreparation SourceFoundation SourceStoredFoundation SourceSignedFoundation
  SourceCapableFoundation SourceCompleteGrowth SourceFastFrontend SourcePreludeParse
  CachedConcreteFrontend CachedGeneralFrontend SourceModelExtension SourceInstalledInvariant
  SourceClaims SourceRecursorEvidence MajorPreparation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCompleteFastBodies.
Import BlockInstallation CoreReduction CoreKnot.
Module G:=SourceCompleteGrowth.
Module E:=SourceModelExtension.
Local Opaque SourceFastFrontend.run ExportFastDriver.parseChunks SourcePreludeParse.declarations
  ExportLocated.addressSpace.
Section Interpretation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Definition foundation env(model:EnvModel env)(state:SourceCapableFoundation.State C M H env model):=
  SourceStoredFoundation.foundation C M H env model
    (SourceSignedFoundation.stored C M H env model(SourceCapableFoundation.signed C M H env model state)).

(** Recover the body clause of em_unfold even for stored headers without a const_value. *)
Lemma erased:forall env(model:EnvModel env)ci value,
  G.Body C M H env model ci value->
  forall phi rho us,
    WellDenoted(em_cval model)env phi rho(instL(cv_lparams(toConstantVal ci))us value)/\
    em_cval model(ci_name ci)(Level_substFn phi(cv_lparams(toConstantVal ci))us)=
      interp(em_cval model)env phi rho(instL(cv_lparams(toConstantVal ci))us value).
Proof.
  intros env model ci value[found same]phi rho us.
  rewrite(@WellDenoted_instL V ST (em_cval model)(@em_cval_congr V ST env model)).
  rewrite(@interp_instL V ST (em_cval model)(@em_cval_congr V ST env model)).
  exact(same _ rho).
Qed.

(** The literal, declaration-level Denotes relation applies to the constant,
    body and type at every correctly sized universe substitution. *)
Lemma typed:forall env(model:EnvModel env)ci value,
  Env_find env(ci_name ci)=Some ci->
  (forall phi rho us,length us=length(cv_lparams(toConstantVal ci))->
    WellDenoted(em_cval model)env phi rho(instL(cv_lparams(toConstantVal ci))us value)/\
    em_cval model(ci_name ci)(Level_substFn phi(cv_lparams(toConstantVal ci))us)=
      interp(em_cval model)env phi rho(instL(cv_lparams(toConstantVal ci))us value))->
  forall phi rho us,length us=length(cv_lparams(toConstantVal ci))->
    exists v ty,
      Denotes(em_cval model)env phi rho(EConst(ci_name ci)us)v/\
      Denotes(em_cval model)env phi rho(instL(cv_lparams(toConstantVal ci))us value)v/\
      Denotes(em_cval model)env phi rho(instL(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))ty/\
      IsTy ty/\v ∈ˢ ty.
Proof.
  intros env model ci value found body phi rho us arity.
  destruct(@em_type_ok V ST env model _ ci found phi rho us arity)as[wt[ist member]].
  destruct(body phi rho us arity)as[wv same].
  exists(interp(em_cval model)env phi rho(EConst(ci_name ci)us)),
    (interp(em_cval model)env phi rho(instL(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))).
  split.
  - apply Denotes_of_WellDenoted;exists ci;split;assumption.
  - split.
    + cbn[interp];rewrite found,same;exact(@Denotes_of_WellDenoted V ST _ _ _ _ _ wv).
    + split;[exact(@Denotes_of_WellDenoted V ST _ _ _ _ _ wt)|split;assumption].
Qed.

Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted:forall chunks out,SourceFastFrontend.run mode pins chunks=inr out->
  length(concatBytes chunks)<ExportLocated.addressSpace/\
  exists st fuel(last:EnvModel out),ExportFastDriver.parseChunks chunks=inr st/\
    SourceCheckDecl.checkDeclsPure mode(opsAt mode fuel)pins
      (SourcePreparation.prepare SourcePreludeParse.declarations(st_decls st))=ret out/\
    inhabited(SourceCapableFoundation.State C M H out last)/\
    SourceFoundation.Holds C M H out last/\
    (forall cv value,In(DeclThm cv value)(st_decls st)\/
        In(DeclOpaque cv value)(st_decls st)\/
        (exists hint,In(DeclDefn cv value hint)(st_decls st))->
      forall phi rho us,length us=length(cv_lparams cv)->
      exists v ty,
        Denotes(em_cval last)out phi rho(EConst(cv_name cv)us)v/\
        Denotes(em_cval last)out phi rho(instL(cv_lparams cv)us value)v/\
        Denotes(em_cval last)out phi rho(instL(cv_lparams cv)us(cv_type cv))ty/\
        IsTy ty/\v ∈ˢ ty)/\
    forall pre suffix,SourcePreparation.prepare SourcePreludeParse.declarations(st_decls st)=pre++suffix->
      exists before(prior:EnvModel before),
        SourceCheckDecl.checkDeclsPure mode(opsAt mode fuel)pins pre=ret before/\
        SourceCheckDecl.fold mode(opsAt mode fuel)pins before suffix=ret out/\
        inhabited(SourceCapableFoundation.State C M H before prior)/\
        E.Holds before(em_cval prior)out(em_cval last)/\
        (forall e phi rho,WellDenoted(em_cval prior)before phi rho e->
          Denotes(em_cval last)out phi rho e(interp(em_cval prior)before phi rho e))/\
        forall name cv mi rp rules,Env_find before name=Some(CIRec cv mi rp rules)->
          forall phi k checking,verifiedChecks checking=true->
          forall d e us reduct,getAppFn e=EConst name us->
          MajorPreparation.runIota checking(majorCalls(pureKnot checking k))out d e=ret(Some reduct)->
          SourceClaims.Red out last phi d e reduct.
Proof.
  intros chunks out success.
  destruct(SourceFastFrontend.accepted mode pins chunks out success)as[bounded[st[parsed checked]]].
  change(CachedConcreteFrontend.declarations mode pins
    (SourcePreparation.prepare SourcePreludeParse.declarations(st_decls st))=inr out)in checked.
  destruct(CachedGeneralFrontend.declarations mode pins _ out checked)as[fuel[pure rest]].
  destruct(G.prefixes C M H fuel mode pins verified OccChoice TupleExt TreeMeta _ Env_empty
    (@EnvModel_empty V ST)out(SourceCapableFoundation.empty C M H)pure)
    as[last[[state][initial[values prefixes]]]].
  split;[exact bounded|exists st,fuel,last].
  split;[exact parsed|split;[exact pure|split;[constructor;exact state|split;[exact(foundation out last state)|split]]]].
  - intros cv value records.
    pose(kept:=SourcePreparation.keeps SourcePreludeParse.declarations(st_decls st)).
    destruct records as[member|[member|[hint member]]].
    + pose proof(values _ (kept _ member))as reading.
      change(G.Body C M H out last(CIThm cv)value)in reading.
      exact(typed out last(CIThm cv)value(proj1 reading)
        (fun phi rho us _=>erased out last(CIThm cv)value reading phi rho us)).
    + pose proof(values _ (kept _ member))as reading.
      change(G.Body C M H out last(CIAxiom cv)value)in reading.
      exact(typed out last(CIAxiom cv)value(proj1 reading)
        (fun phi rho us _=>erased out last(CIAxiom cv)value reading phi rho us)).
    + pose proof(values _ (kept _ member))as found.
      change(Env_find out(cv_name cv)=Some(CIDefn cv value hint))in found.
      exact(typed out last(CIDefn cv value hint)value found
        (@em_unfold V ST out last _ (CIDefn cv value hint)value found eq_refl)).
  - intros pre suffix equal.
    destruct(prefixes pre suffix equal)as[before[prior[first[later[[old]ext]]]]].
    exists before,prior.
    split;[exact first|split;[exact later|split;[constructor;exact old|split;[exact ext|split]]]].
    + intros e phi rho wd;destruct(E.denotation _ _ _ _ ext e phi rho wd)as[same valid].
      rewrite <-same;exact(@Denotes_of_WellDenoted V ST _ _ _ _ _ valid).
    + pose proof(SourceInstalledInvariant.recursors C M H before prior
        (SourceFoundation.semantic C M H before prior(foundation before prior old)))as laws.
      intros name cv mi rp rules found phi k checking ok.
      exact(laws name cv mi rp rules found out last ext(E.lookup _ _ _ _ ext _ _ found)phi k checking ok
        (fun n m _ verified'=>SourceFoundation.pure C M H out last(foundation out last state)phi n m verified')).
Qed.
End Interpretation.
End SourceCompleteFastBodies.
Print Assumptions SourceCompleteFastBodies.accepted.
