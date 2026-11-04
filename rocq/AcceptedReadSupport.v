(** Derive the lookup support consumed by the constructed LFP values from
    actual former/constructor checks and retained positivity data. Remaining
    syntactic services are raw whnf support and old literal signatures; they
    are explicit and are not inferred from semantic reduction. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity FlatBlockAccess CtorDataExtraction
  FormerCheckFacts FormerLookupFacts CtorCheckFacts ConstructorGroupFacts RecordedConstructorChecks
  ReadNameSupport FlatNameSupport CrestNameSupport AcceptedNameContext DatumNameSupport.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedReadSupport.
Import BlockInstallation BlockPositivity.
Lemma pi_fields:forall e env,constsResolve env e=true->forall x,In x(fst(InductiveBlocks.piBinders e))->constsResolve env x=true.
Proof.
  induction e;intros env he x hx;try contradiction.
  cbn[constsResolve]in he;apply andb_true_iff in he as[ha hb].
  cbn[InductiveBlocks.piBinders]in hx;destruct(InductiveBlocks.piBinders e2)as[ds last]eqn:hp;cbn[fst]in hx;destruct hx as[<-|hx];[exact ha|apply(IHe2 _ hb x);exact hx].
Qed.
Lemma first:forall(A:Type)n(xs:list A)x,In x(firstn n xs)->In x xs.
Proof. intros A n;induction n;intros[|a xs]x hx;try contradiction;cbn[firstn]in hx;destruct hx as[<-|hx];[left;reflexivity|right;eapply IHn;exact hx]. Qed.
Lemma skip:forall(A:Type)n(xs:list A)x,In x(skipn n xs)->In x xs.
Proof. intros A n;induction n;intros[|a xs]x hx;try contradiction;try exact hx;right;eapply IHn;exact hx. Qed.
Lemma sum_checked:forall ops env0 env t lps np ni s prop large cvTa cs out sorts,
  checkSumCtors ops env0 env t lps np ni s prop large cvTa cs=ret(out,sorts)->
  forall cv nf,In(cv,nf)out->checkConstantVal ops env cv=ret tt.
Proof.
  intros ops env0 env t lps np ni s prop large cvTa cs out sorts hr cv nf hi.
  destruct(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr)as[he hitems];subst out.
  apply In_nth_error in hi as[j hj];destruct(hitems j cv nf hj)as[us[hu hc]].
  exact(proj1(proj2(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc))).
Qed.
Lemma block_checked:forall ops env0 env p members css sorts,
  checkBlockCtors ops env0 env p members=ret(css,sorts)->
  forall cv nf,In(cv,nf)(concat css)->checkConstantVal ops env cv=ret tt.
Proof.
  intros ops env0 env p members;induction members as[|[ms cvTa]members ih];intros css sorts hr cv nf hi;cbn[checkBlockCtors]in hr.
  - inversion hr;subst;contradiction.
  - apply bind_ok in hr as[[cs ss][hc hr]];apply bind_ok in hr as[[rest rs][ht hr]];inversion hr;subst css sorts.
    cbn[concat]in hi;apply in_app_iff in hi as[hi|hi];[eapply sum_checked;[exact hc|exact hi]|eapply ih;eassumption].
Qed.
Section Accepted.
Variables(ops:CheckerOps)(env0 env1:Env)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)
  (cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)(ids:nat->list Expr)
  (ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))(dss:list(list FlatBlockAccessibility.CtorDatum))
  (checkedSorts:list(list(list Level))).
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis old_types:forall name ci,Env_find env0 name=Some ci->constsResolve env0(cv_type(toConstantVal ci))=true.
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,checkedSorts).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Hypothesis whnf:forall dep e nf,opWhnf ops env1 dep e=ret nf->constsResolve env1 e=true->constsResolve env1 nf=true.
Hypothesis literal_support:forall m d,In d(nth m dss[])->forall e,
  In e(FlatBlockAccessibility.normalFields ctx d++FlatBlockAccessibility.resultIndices ctx d)->FlatNameSupport.literals env0 e=true.
Theorem former:forall m cv,nth_error cvs m=Some cv->
  ReadNameSupport.Fields env0(FormerCheckFacts.parameters(ctxNumParams ctx)cv) /\ReadNameSupport.Fields env0(ids m).
Proof.
  intros m cv hc;pose proof(AcceptedNameContext.checked _ _ _(AcceptedNameContext.stored _ _ _ _ _ _ _ accepted cv(nth_error_In _ _ hc)))as ht.
  rewrite(index_fields _ _ hc);split;intros e he;apply ReadNameSupport.raw;eapply pi_fields;[exact ht| |exact ht|].
  - eapply first;exact he.
  - eapply skip;exact he.
Qed.
Theorem datum:forall m d,In d(nth m dss[])->
  ReadNameSupport.Fields env0(FlatBlockAccessibility.normalFields ctx d) /\
  ReadNameSupport.Fields env0(FlatBlockAccessibility.resultIndices ctx d).
Proof.
  intros m d hd;destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[out[hc[ho[hj[hout hdata]]]]]]]]]].
  destruct hdata as[hcheck[hn[he[ty[su[hcrest[hi hs]]]]]]].
  assert(hcv:checkConstantVal ops env1 cv=ret tt).
  { eapply block_checked;[exact groups_run|apply in_concat;exists cs;split;[eapply nth_error_In;exact hc|eapply nth_error_In;exact hj]]. }
  assert(hcr:constsResolve env1(FlatBlockAccessibility.datumCrest d)=true).
  { eapply CrestNameSupport.crest;[exact hcrest|rewrite CrestNameSupport.levels;eapply AcceptedNameContext.checked;exact hcv|].
    exact(AcceptedNameContext.images _ _ _ _ _ _ _ _ _ accepted context_run unique old_types). }
  apply(DatumNameSupport.previous ops env1 ctx whnf env0 d).
  - intros n hname hres;unfold resolved in *;rewrite(AcceptedNameContext.back _ _ _ _ _ _ _ _ _ accepted context_run n hname)in hres;exact hres.
  - exact hcheck.
  - exact hcr.
  - exact(literal_support m d hd).
Qed.
Theorem support:forall m cv,nth_error cvs m=Some cv->
  ReadNameSupport.Support env0 ctx ids(fun q=>nth q dss[])(FormerCheckFacts.parameters(ctxNumParams ctx)cv).
Proof.
  intros m cv hc;constructor.
  - exact(proj1(former _ _ hc)).
  - intros q hq;pose proof(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ accepted context_run)as hn.
    assert(hq':q<length cvs)by(rewrite <-hn,length_map in hq;exact hq).
    exact(proj2(former q(nth q cvs InductiveBlocks.defaultCV)(nth_error_nth' _ _ hq'))).
  - intros q hq fs hf;unfold FlatBlockAccessibility.fields in hf;apply in_map_iff in hf as[d[<- hd]];exact(proj1(datum q d hd)).
  - intros q hq j;unfold FlatBlockAccessibility.results;destruct(nth_error(nth q dss[])j)as[d|]eqn:hd.
    + assert(hmap:nth_error(map(FlatBlockAccessibility.resultIndices ctx)(nth q dss[]))j=Some(FlatBlockAccessibility.resultIndices ctx d))by(rewrite nth_error_map,hd;reflexivity).
      rewrite(nth_error_nth _ _ []hmap);exact(proj2(datum q d(nth_error_In _ _ hd))).
    + apply nth_error_None in hd;rewrite nth_overflow by(rewrite length_map;exact hd);intros e he;contradiction.
Qed.
End Accepted.
End AcceptedReadSupport.
Print Assumptions AcceptedReadSupport.support.
