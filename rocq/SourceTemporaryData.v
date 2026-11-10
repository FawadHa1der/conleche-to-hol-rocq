(** Existing projection and eta value contracts survive temporary former
    installation over arbitrary prior inductives. New eta formers cannot
    participate yet: their designated constructors are absent by the actual
    accepted constructor checks. No empty-table or basis-only premise is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  EnvironmentGrowth SourceModelExtension SourceProjectionTypes SourceProjectionFields SourceProjectionInvariant
  SourceEtaValues SourceTablePresence TemporarySyntaxScopes TemporaryConstructorAbsence TemporaryConstructorTargets
  FormerCheckFacts FormerLookupFacts AcceptedNameContext.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTemporaryData.
Import BlockInstallation BlockPositivity.
Section Growth.
Context{V:Type}{ST:SetTheory V}.
Theorem tables:forall (env:Env)(cval:Name->(Name->nat)->V)(next:Env)(nextval:Name->(Name->nat)->V),EnvironmentGrowth.Grows env cval next nextval->
  SourceTablePresence.Holds env->SourceTablePresence.Holds next /\
    forall n i,Env_findProj next n i=Env_findProj env n i.
Proof.
  intros env cval next nextval hg;induction hg;intro hp.
  - split;[exact hp|reflexivity].
  - destruct(IHhg hp)as[hp' he];split.
    + exact(SourceTablePresence.cons env ci hp' H).
    + intros n i;rewrite(SourceTablePresence.projections_cons env ci hp' H);apply he.
Qed.
End Growth.
Section Stage.
Context{V:Type}{ST:SetTheory V}.
Variables(ops:CheckerOps)(env0 env1:Env)(cval0 cval1:Name->(Name->nat)->V)
  (rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(ctors:list(list(ConstantVal*nat)))(sorts:list(list(list Level))).
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis groups:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis growth:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Local Definition extension:=SourceModelExtension.grows env0 cval0 env1 cval1 growth.
Theorem eta_former_back:forall name cv caps c ctor np nf,
  Env_find env1 name=Some(CIInd cv caps)->Env_find env1 c=Some(CICtor ctor np nf)->
  caps_eta caps=true->caps_etaCtor caps=c->Env_find env0 name=Some(CIInd cv caps).
Proof.
  intros name cv caps c ctor np nf hf hc heta hname.
  destruct(Name_mem name(ctxNames ctx))eqn:hnew.
  - apply FormerCheckFacts.name_mem_true in hnew;apply In_nth_error in hnew as[m hm].
    pose proof(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ accepted context_run)as hnames.
    rewrite <-hnames,nth_error_map in hm;destruct(nth_error cvs m)as[cv'|]eqn:hcv;try discriminate.
    inversion hm;subst name.
    pose proof(FormerLookupFacts.lookup cvs p isRec 0 env0 ltac:(rewrite hnames;exact unique)m cv' hcv)as hl.
    rewrite <-(TemporarySyntaxScopes.output _ _ _ _ _ _ _ accepted)in hl.
    replace(0+m)with m in hl by lia;rewrite hf in hl;inversion hl;subst cv' caps.
    pose proof(TemporaryConstructorAbsence.eta_absent _ _ _ _ _ _ _ _ _ accepted groups m
      ltac:(apply nth_error_Some;rewrite hcv;discriminate)heta)as hn.
    rewrite hname,hc in hn;discriminate.
  - rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ accepted)in hf.
    rewrite FormerLookupFacts.other in hf;[exact hf|].
    rewrite(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ accepted context_run).
    intro hi;apply FormerCheckFacts.name_mem_true in hi;congruence.
Qed.
Theorem eta:SourceEtaValues.Holds env0 cval0->SourceEtaValues.Holds env1 cval1.
Proof.
  intros old name cv caps c ctor np nf hf hc heta hname hres hresc hlevels phi us vs xs ps major
    hu hv heq hx hp hcs hts ht hm hne hmajor hparams hfields.
  pose proof(eta_former_back _ _ _ _ _ _ _ hf hc heta hname)as hf0.
  pose proof hc as hc0;rewrite(TemporarySyntaxScopes.output _ _ _ _ _ _ _ accepted)in hc0.
  apply TemporaryConstructorTargets.constructor_back in hc0.
  rewrite(SourceProjectionInvariant.head env0 cval0 env1 cval1 extension c _ hc0)in hcs,hne|-*.
  rewrite(SourceProjectionInvariant.head env0 cval0 env1 cval1 extension name _ hf0)in hts,ht,hm.
  exact(old name cv caps c ctor np nf hf0 hc0 heta hname hres hresc hlevels phi us vs xs ps major
    hu hv heq hx hp hcs hts ht hm hne hmajor hparams hfields).
Qed.
Theorem projection_types:SourceTablePresence.Holds env0->SourceProjectionTypes.Holds env0 cval0->
  SourceProjectionTypes.Holds env1 cval1.
Proof.
  intros hp ht;apply(SourceProjectionInvariant.types env0 cval0 env1 cval1 extension);[|exact ht].
  intros n i entry hf;rewrite(proj2(tables env0 cval0 env1 cval1 growth hp)n i)in hf;exact hf.
Qed.
Theorem projection_fields:SourceTablePresence.Holds env0->SourceProjectionInvariant.ConstructorNames env0->
  SourceProjectionFields.Holds env0 cval0->SourceProjectionFields.Holds env1 cval1.
Proof.
  intros hp hn ht;apply(SourceProjectionInvariant.fields env0 cval0 env1 cval1 extension);[|exact hn|exact ht].
  intros n i entry hf;rewrite(proj2(tables env0 cval0 env1 cval1 growth hp)n i)in hf;exact hf.
Qed.
End Stage.
End SourceTemporaryData.
Print Assumptions SourceTemporaryData.eta.
Print Assumptions SourceTemporaryData.projection_types.
