(** Actual block uniformity makes canonical and instantiated constructor
    crests deeply free of their own member names. Full PosD preservation
    then gives name-free retained fields/results, including containers. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockTail
  CtorWalkFacts BlockHoleFacts FormerCheckFacts NestedRootData NestedDataRows
  MemberNameSyntax MemberNameAnnotations MemberNameContext NestedMemberFree NestedPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module NestedUniformCrests.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Theorem pass:forall ops env raw rec q ctx holes,
  checkBlockPass ops env raw rec=ret q->
  blockNestCtx(passShape q)(passFormers q)(Env_find(passEnv q))=ret(ctx,holes)->
  nestUniform ctx(passCtors q)=ret tt.
Proof.
  intros ops env raw rec q ctx holes run context;unfold checkBlockPass in run.
  apply bind_ok in run as[[env1[cvs p]][formers run]].
  apply bind_ok in run as[[css sorts][constructors run]].
  apply bind_ok in run as[[ctx' holes'][context' run]].
  apply bind_ok in run as[[reading classes][classrun run]].
  apply bind_ok in run as[[kinds[normals mid]][positivity run]].
  apply bind_ok in run as[final[seeds run]];inversion run;subst q.
  cbn[passShape passFormers passEnv]in context;rewrite context' in context;inversion context;subst ctx' holes'.
  destruct(ConstructorWalkFacts.checkBlockPositivity_run _ _ _ _ _ _ _ _ _ positivity)
    as[ctx'[holes'[outputs[context''[uniform rest]]]]].
  rewrite context' in context'';inversion context'';subst;exact uniform.
Qed.
Theorem canonical:forall ctx css,nestUniform ctx css=ret tt->forall cs ctor nf,
  In cs css->In(ctor,nf)cs->cv_lparams ctor=ctxLps ctx->
  exists crest,nestCanonCrest(ctxNames ctx)(map LParam(cv_lparams ctor))(ctxNumParams ctx)(cv_type ctor)=Some crest/\
    nestOcc(ctxNames ctx)0 0 crest=false.
Proof.
  intros ctx css uniform cs ctor nf row item levels.
  pose proof(nestUniform_inv ctx css uniform cs(ctor,nf)row item)as guard.
  cbn[fst]in guard;unfold nestUniformOk,nestRootCanon in guard;apply andb_true_iff in guard as[_ guard].
  rewrite levels,BlockHoleFacts.instantiateLevels_identity in guard.
  rewrite levels;destruct(nestCanonCrest(ctxNames ctx)(map LParam(ctxLps ctx))(ctxNumParams ctx)(cv_type ctor))as[crest|]eqn:canon;try discriminate.
  exists crest;split;[reflexivity|apply negb_true_iff;exact guard].
Qed.
Section Accepted.
Variables(ops:CheckerOps)(env0 env1:Env)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)
  (cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)(ctors:list(list(ConstantVal*nat)))
  (data:list(list NestedRootData.Datum)).
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis uniform:nestUniform ctx ctors=ret tt.
Hypothesis alignment:Forall2(Forall2(NestedRootData.Matches ops env1 ctx holes))ctors data.
Theorem crest:forall m d,In d(nth m data[])->
  checkConstantVal ops env1(NestedRootData.source d)=ret tt->cv_lparams(NestedRootData.source d)=ctxLps ctx->
  MemberNameSyntax.occDeep(ctxNames ctx)(NestedRootData.crest d)=false.
Proof.
  intros m d inside check levels.
  destruct(NestedDataRows.datum _ _ _ _ _ _ alignment m d inside)
    as[cs[j[cv[nf[row[selected[source[count checked]]]]]]]].
  cbn[fst]in source.
  destruct(canonical ctx ctors uniform cs cv nf(nth_error_In _ _ row)(nth_error_In _ _ selected)ltac:(rewrite <-source;exact levels))
    as[canon[canonical_run free]].
  destruct checked as[_[crest_run rest]].
  rewrite levels,BlockHoleFacts.instantiateLevels_identity in crest_run.
  assert(closed:hasFvar(cv_type(NestedRootData.source d))=false).
  { destruct(checkConstantVal_inv _ _ _ check)as[_[_[_[_[hf rest']]]]];exact hf. }
  eapply MemberNameAnnotations.crest;[exact crest_run|exact closed| |exact free| |].
  - rewrite <-source in canonical_run;rewrite levels in canonical_run.
    rewrite(proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))));exact canonical_run.
  - exact(MemberNameContext.parameters _ _ _ _ _ _ _ _ _ accepted context_run unique).
  - exact(MemberNameContext.members _ _ _ _ _ _ _ _ _ accepted context_run unique).
Qed.
Hypothesis normal:forall d e nf,opWhnf ops env1 d e=ret nf->
  MemberNameSyntax.occDeep(ctxNames ctx)e=false->MemberNameSyntax.occDeep(ctxNames ctx)nf=false.
Theorem retained:forall m d,In d(nth m data[])->
  checkConstantVal ops env1(NestedRootData.source d)=ret tt->cv_lparams(NestedRootData.source d)=ctxLps ctx->
  Forall(fun e=>MemberNameSyntax.occDeep(ctxNames ctx)e=false)(NestedRootData.fields d)/\
    MemberNameSyntax.occDeep(ctxNames ctx)(NestedRootData.result d)=false.
Proof.
  intros m d inside check levels;pose proof(crest m d inside check levels)as free.
  destruct(NestedDataRows.datum _ _ _ _ _ _ alignment m d inside)
    as[cs[j[cv[nf[row[selected[source[count[universe[crest_run[ty[sv[trees[infer[sort[deriv rest]]]]]]]]]]]]]]]].
  exact(NestedMemberFree.derived ops env1 ctx normal _ trees deriv free).
Qed.
End Accepted.
End NestedUniformCrests.
Print Assumptions NestedUniformCrests.retained.
