(** Constructor-environment support for the graph recursor is derived
    directly from accepted declarations and the retained flat data. This
    forward support does not require any literal pullback premise. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity FlatBlockAccess CtorDataExtraction
  FormerCheckFacts FormerLookupFacts RecordedConstructorChecks ReadNameSupport FlatNameSupport CrestNameSupport
  AcceptedNameContext DatumNameSupport AcceptedReadSupport ResolvedReading.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorReadSupport.
Import BlockInstallation BlockPositivity.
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
Lemma crest:forall m d,In d(nth m dss[])->
  FlatBlockAccessibility.DatumChecked ops env1 ctx d /\constsResolve env1(FlatBlockAccessibility.datumCrest d)=true.
Proof.
  intros m d hd;destruct(RecordedConstructorChecks.datum _ _ _ _ _ _ _ alignment m d hd)
    as[cs[os[j[cv[nf[out[hc[ho[hj[hout hdata]]]]]]]]]].
  destruct hdata as[hcheck[hn[he[ty[su[hcrest[hi hs]]]]]]];split;[exact hcheck|].
  eapply CrestNameSupport.crest;[exact hcrest|rewrite CrestNameSupport.levels;eapply AcceptedNameContext.checked|].
  - eapply AcceptedReadSupport.block_checked;[exact groups_run|apply in_concat;exists cs;split;[eapply nth_error_In;exact hc|eapply nth_error_In;exact hj]].
  - exact(AcceptedNameContext.images _ _ _ _ _ _ _ _ _ accepted context_run unique old_types).
Qed.
Lemma datum:forall m d,In d(nth m dss[])->
  ReadNameSupport.Fields env1(FlatBlockAccessibility.normalFields ctx d) /\
  ReadNameSupport.Fields env1(FlatBlockAccessibility.resultIndices ctx d).
Proof.
  intros m d hd;destruct(crest m d hd)as[hc hr].
  destruct(DatumNameSupport.current ops env1 ctx whnf d hc hr)as[hf[ha[hi hh]]];auto.
Qed.
Theorem support:forall cv nf,In(cv,nf)(concat ctors)->
  ReadNameSupport.Support env1 ctx ids(fun q=>nth q dss[])(FormerCheckFacts.parameters(ctxNumParams ctx)cv).
Proof.
  intros cv nf hc;constructor.
  - intros e he;apply ReadNameSupport.raw;eapply AcceptedReadSupport.pi_fields.
    + eapply AcceptedNameContext.checked;eapply AcceptedReadSupport.block_checked;[exact groups_run|exact hc].
    + eapply AcceptedReadSupport.first;exact he.
  - intros m hm e he;pose proof(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ accepted context_run)as hn.
    assert(hm':m<length cvs)by(rewrite <-hn,length_map in hm;exact hm).
    pose proof(nth_error_nth' cvs InductiveBlocks.defaultCV hm')as hcv.
    rewrite(index_fields _ _ hcv)in he;apply ReadNameSupport.raw.
    apply(ResolvedReading.constsResolve_extend _ _(AcceptedNameContext.growth _ _ _ _ _ _ _ accepted)).
    eapply AcceptedReadSupport.pi_fields.
    + eapply AcceptedNameContext.checked;apply(AcceptedNameContext.stored _ _ _ _ _ _ _ accepted);eapply nth_error_In;exact hcv.
    + eapply AcceptedReadSupport.skip;exact he.
  - intros m hm fs hf;unfold FlatBlockAccessibility.fields in hf;apply in_map_iff in hf as[d[<- hd]];exact(proj1(datum m d hd)).
  - intros m hm j;unfold FlatBlockAccessibility.results;destruct(nth_error(nth m dss[])j)as[d|]eqn:hd.
    + assert(hmap:nth_error(map(FlatBlockAccessibility.resultIndices ctx)(nth m dss[]))j=Some(FlatBlockAccessibility.resultIndices ctx d))by(rewrite nth_error_map,hd;reflexivity).
      rewrite(nth_error_nth _ _ []hmap);exact(proj2(datum m d(nth_error_In _ _ hd))).
    + apply nth_error_None in hd;rewrite nth_overflow by(rewrite length_map;exact hd);intros e he;contradiction.
Qed.
End Accepted.
End ConstructorReadSupport.
Print Assumptions ConstructorReadSupport.support.
