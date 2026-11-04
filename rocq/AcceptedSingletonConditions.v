(** Assemble the indexed singleton decoder condition from the accepted
    constructor groups and retained data. Every field condition and index
    fit is constructed from source runs. The small constructor counts are
    raw metadata, supplied by LargeConstructorGroups.counts; parameter
    fitting, source services, crest grading and index universes stay visible. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple TupleTower Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FlatBlockAccess
  IndexedCtor IndexedSingletonDecode IndexedSingletonFields ConstructorBatchFacts ConstructorGroupFacts
  CtorDataExtraction AcceptedCtorReturn FormerCheckFacts FormerReplacementReading BlockParameterValues
  SourceClaims AcceptedSingletonFields RetainedIndexFit.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedSingletonConditions.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Conditions.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ops:CheckerOps)(ctx:NestCtx)(phi:Name->nat)
  (u:nat->nat)(ids:nat->list Expr)(base:nat->V)(pvals:list V)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (p:InductiveBlocks.BlockShape)(cvs:list ConstantVal)(find:Name->option ConstantInfo)(holes:list Expr)
  (env0:Env)(cvTa:nat->ConstantVal)(prop:bool)(css:list(list(ConstantVal*nat)))
  (sorts:nat->list(list Level))(outs:nat->list(list NestFieldKind*Expr)).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation params:=(HoleMonotonicity.consList pvals base).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation fields:=(FlatBlockAccessibility.fields ctx data).
Local Abbreviation results:=(FlatBlockAccessibility.results ctx data).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Hypothesis context_run:blockNestCtx p cvs find=ret(ctx,holes).
Hypothesis group_length:length css=k.
Hypothesis member:forall m,m<length css->InductiveBlocks.findNameIdx(ctxNames ctx)(nth m(ctxNames ctx)NAnon)=Some m.
Hypothesis accepted:forall m cs,nth_error css m=Some cs->checkSumCtors ops env0 env(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)
  (length(ids m))(ctxSort ctx)prop true(cvTa m)cs=ret(cs,sorts m).
Hypothesis matches:forall m cs,nth_error css m=Some cs->ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.DatumMatches ops env ctx holes)cs(outs m)(data m).
Hypothesis levels:forall cv nf,In(cv,nf)(concat css)->cv_lparams cv=ctxLps ctx.
Hypothesis counts:forall cs,In cs css->length cs<=1.
Hypothesis infer:forall psi dep e ty,opInfer ops env dep e=ret ty->SourceClaims.Full env model psi dep e ty.
Hypothesis sort:forall psi dep ty l,opEnsureSort ops env dep ty=ret l->SourceClaims.Red env model psi dep ty(ESort l).
Hypothesis whnf:WhnfTypeReading cval env phi ops.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis graded:forall m,m<k->forall d,In d(data m)->GradedOn cval env phi
  (MemberHoleFrames.accRel C M H cval env phi w k u ids params)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis parameter_fit:forall cv nf,In(cv,nf)(concat css)->
  HoleMonotonicity.SpineFit cval env phi base(FormerCheckFacts.parameters(ctxNumParams ctx)cv)pvals.
Hypothesis former_apps:FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)(frame carrier).
Hypothesis parameter_length:length pvals=ctxNumParams ctx.
Hypothesis index_props:forall m,m<k->u m=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi params(ids m)).
Theorem conditions:w=0->IndexedSingletonDecode.Conditions C M H cval env phi w k u indices frame fields results
  (fun m=>length(ids m))(fun m=>TupleTowers.teleOfFields C M H cval env phi params(ids m)).
Proof.
  intros hz m hm;assert(hmb:m<length css)by lia.
  set(cs:=nth m css[]).
  assert(hcs:nth_error css m=Some cs)by(apply nth_error_nth';exact hmb).
  pose proof(matches m cs hcs)as hmatches.
  destruct(ConstructorDataExtraction.triple_lengths _ _ _ _ _ _ _ hmatches)as[hl1 hl2].
  split.
  - unfold FlatBlockAccessibility.fields;rewrite length_map;pose proof(counts cs(nth_error_In _ _ hcs));lia.
  - split;[exact(index_props m hm)|intros j hj].
    assert(hjd:j<length(data m))by(unfold FlatBlockAccessibility.fields in hj;rewrite length_map in hj;exact hj).
    set(d:=nth j(data m)FlatBlockAccessibility.defaultDatum).
    assert(hd:nth_error(data m)j=Some d)by(apply nth_error_nth';exact hjd).
    assert(hdin:In d(data m))by(eapply nth_error_In;exact hd).
    destruct(ConstructorBatchFacts.triple_right _ _ _ _ _ _ _ hmatches d hdin)as[[cv nf][recorded[hca[hout hmatch]]]].
    assert(hall:In(cv,nf)(concat css))by(apply in_concat;exists cs;split;[eapply nth_error_In;exact hcs|exact hca]).
    apply In_nth_error in hca as[jc hjc].
    destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ (accepted m cs hcs))jc cv nf hjc)as[us[hus hc]].
    assert(ht:TypeAt cval env phi(frame carrier)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
    { exact(proj1(graded m hm d hdin(frame carrier)(frame carrier)
        ltac:(apply(MemberHoleFrames.accRel_refl C M H cval env phi w k u ids params);apply(Tuples.lfpTuple_mem C M H)))). }
    assert(hfs:nth j(fields m)[]=FlatBlockAccessibility.normalFields ctx d).
    { apply nth_error_nth;unfold FlatBlockAccessibility.fields;rewrite nth_error_map,hd;reflexivity. }
    assert(hres:nth j(results m)[]=FlatBlockAccessibility.resultIndices ctx d).
    { apply nth_error_nth;unfold FlatBlockAccessibility.results;rewrite nth_error_map,hd;reflexivity. }
    rewrite hfs,hres;split.
    + eapply(AcceptedSingletonFields.determines C M H env model ops ctx infer sort phi whnf p cvs find holes context_run
        env0 cv nf(cvTa m)(nth m(ctxNames ctx)NAnon)m(length(ids m))(ctxSort ctx)prop cv us d recorded
        (levels cv nf hall)(member m hmb)hc hz hmatch
        (FormerCheckFacts.parameters(ctxNumParams ctx)cv)(ConstructorGroupFacts.parameterBody(ctxNumParams ctx)cv)
        (frame carrier)base pvals).
      * exact(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc).
      * exact(parameter_fit cv nf hall).
      * exact former_apps.
      * exact(scoped m hm d hdin).
      * exact ht.
      * exact(BlockParameterValues.actual_params C M H cval env phi p cvs find ctx holes context_run u ids base pvals carrier parameter_length).
    + destruct(AcceptedConstructorReturn.accepted_block_return p cvs find ctx holes context_run ops env0 env cv nf(cvTa m)
        (nth m(ctxNames ctx)NAnon)m(length(ids m))(ctxSort ctx)prop true cv us recorded d(levels cv nf hall)(member m hmb)hc hmatch)
        as[ty[hh har]].
      intros xs hx;exact(RetainedIndexFit.tuple_fit C M H cval env phi ops ctx w u ids params data whnf m d ty hm(proj1 hmatch)
        (scoped m hm d hdin)ht hh har xs hx).
Qed.
End Conditions.
End AcceptedSingletonConditions.
Print Assumptions AcceptedSingletonConditions.conditions.
