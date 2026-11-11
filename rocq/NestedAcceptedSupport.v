(** Full nested retained reading support from actual constructor checks,
    uniformity and absolute sorts. All temporary-to-old lookup obligations
    are derived; no flat-kind hypothesis or literal-support kit is supplied. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenTyping FlatBlockAccess
  FormerCheckFacts FormerLookupFacts AcceptedBlockFrames AcceptedNameContext AcceptedReadSupport
  BlockHoleFacts FlatConstructorInstall CrestBindingSyntax CrestNameSupport ReadNameSupport FlatNameSupport
  FormerLiteralSupport MemberNameSyntax NestedUniformCrests NestedRetainedSupport NestedLiteralInputs
  NestedRootData NestedDataRows NestedConstructorChecks NestedConstructorOutputs NestedAbsoluteData NestedSemanticData
  SourceFrame SourceLiteralInputs.
Import ListNotations.
Unset Implicit Arguments.
Module NestedAcceptedSupport.
Import BlockInstallation BlockPositivity OpenTyping.
Section Accepted.
Variables(ops:CheckerOps)(env0 env1:Env)(np:nat)(decl:list ConstantInfo)(rawp p:InductiveBlocks.BlockShape)(rec:bool)
  (cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)(ids:nat->list Expr)
  (ctors:list(list(ConstantVal*nat)))(sorts:list(list(list Level)))(data:list(list NestedRootData.Datum)).
Hypothesis shape:InductiveBlocks.blockShape np decl=Some rawp.
Hypothesis accepted:checkBlockInds ops env0 rawp rec=ret(env1,(cvs,p)).
Hypothesis context:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis old_types:forall name ci,Env_find env0 name=Some ci->constsResolve env0(cv_type(toConstantVal ci))=true.
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis groups:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:Forall2(Forall2(NestedRootData.Matches ops env1 ctx holes))ctors data.
Hypothesis uniform:nestUniform ctx ctors=ret tt.
Hypothesis absolute:checkAbsCtorSortsAll ops env1 ctx ctors(map(map(NestedConstructorOutputs.output ctx))data)=ret tt.
Hypothesis normal_raw:forall d e nf,opWhnf ops env1 d e=ret nf->constsResolve env1 e=true->constsResolve env1 nf=true.
Hypothesis normal_free:forall d e nf,opWhnf ops env1 d e=ret nf->MemberNameSyntax.occDeep(ctxNames ctx)e=false->MemberNameSyntax.occDeep(ctxNames ctx)nf=false.
Hypothesis normal_frames:forall d e nf,opWhnf ops env1 d e=ret nf->SourceFrame.Frame d e->SourceFrame.Frame d nf.
Hypothesis literal_inputs:forall d e ty,opInfer ops env1 d e=ret ty->SourceLiteralInputs.guarded env1 e=true.
Lemma metadata:forall m d,In d(nth m data[])->checkConstantVal ops env1(NestedRootData.source d)=ret tt/\
  cv_lparams(NestedRootData.source d)=ctxLps ctx/\NestedRootData.Checked ops env1 ctx holes d.
Proof. exact(NestedConstructorChecks.datum ops env0 env1 np decl rawp p rec cvs ctx holes ids ctors sorts data shape accepted context index_fields groups alignment). Qed.
Lemma absolute_datum:forall m d,In d(nth m data[])->NestedAbsoluteData.Checked ops env1 ctx d.
Proof.
  pose proof(NestedAbsoluteData.groups ops env1 ctx holes ctors data alignment absolute)as all.
  intros m d inside;destruct(nth_error data m)as[row|]eqn:atrow.
  - rewrite(nth_error_nth _ _ []atrow)in inside;exact(proj1(Forall_forall _ _)(proj1(Forall_forall _ _)all row(nth_error_In _ _ atrow))d inside).
  - apply nth_error_None in atrow;rewrite nth_overflow in inside by exact atrow;contradiction.
Qed.
Lemma framed:forall m d,In d(nth m data[])->SourceFrame.Frame(hiAt ctx 0)(NestedRootData.crest d).
Proof.
  intros m d inside;destruct(metadata m d inside)as[check[levels[_[crest_run rest]]]].
  rewrite levels,BlockHoleFacts.instantiateLevels_identity in crest_run.
  destruct(FlatConstructorInstallation.checkConstantVal_scope _ _ _ check)as[free bound].
  pose proof(AcceptedBlockFrames.bindings _ _ _ _ _ _ _ _ _ accepted context unique)as bindings.
  pose proof(AcceptedBlockFrames.depth _ _ _ _ _ context)as depth.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)as[names[lps[count[params members]]]].
  rewrite <-depth;apply(CrestBindingSyntax.frame(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes
    (cv_type(NestedRootData.source d))(NestedRootData.crest d)(eq_sym(proj1(BlockHoleFacts.nestHoles_vars _ _ members)))ltac:(lia)bound bindings crest_run).
Qed.
Lemma crest_support:forall m d,In d(nth m data[])->constsResolve env1(NestedRootData.crest d)=true.
Proof.
  intros m d inside;destruct(metadata m d inside)as[check[levels[_[crest_run rest]]]].
  eapply CrestNameSupport.crest;[exact crest_run|rewrite CrestNameSupport.levels;exact(AcceptedNameContext.checked _ _ _ check)|].
  exact(AcceptedNameContext.images _ _ _ _ _ _ _ _ _ accepted context unique old_types).
Qed.
Lemma literals:forall m d,In d(nth m data[])->forall e,
  In e(NestedRetainedSupport.fields ctx d++NestedRetainedSupport.indices ctx d)->FlatNameSupport.literals env0 e=true.
Proof.
  intros m d inside e selected;apply(SourceLiteralInputs.old_literals e env0 env1).
  - exact(FormerLiteralSupport.nat_guard_old _ _ _ _ _ _ _ _ _ accepted context unique old_types).
  - exact(FormerLiteralSupport.str_guard_old _ _ _ _ _ _ _ _ _ accepted context unique old_types).
  - exact(NestedLiteralInputs.datum ops env1 ctx literal_inputs normal_frames holes d(proj2(proj2(metadata m d inside)))
      (framed m d inside)(absolute_datum m d inside)e selected).
Qed.
Theorem datum:forall m d,In d(nth m data[])->
  ReadNameSupport.Fields env0(NestedRetainedSupport.fields ctx d)/\ReadNameSupport.Fields env0(NestedRetainedSupport.indices ctx d).
Proof.
  intros m d inside;destruct(metadata m d inside)as[check[levels checked]].
  destruct(NestedUniformCrests.retained ops env0 env1 rawp p rec cvs ctx holes ctors data accepted context unique uniform alignment normal_free
    m d inside check levels)as[fields_free result_free].
  apply(NestedRetainedSupport.previous ops env1 ctx normal_raw env0 holes d).
  - intros n absent resolved_new;unfold resolved in *;rewrite(AcceptedNameContext.back _ _ _ _ _ _ _ _ _ accepted context n absent)in resolved_new;exact resolved_new.
  - exact checked.
  - exact(crest_support m d inside).
  - exact fields_free.
  - exact result_free.
  - exact(literals m d inside).
Qed.
Theorem former:forall m cv,nth_error cvs m=Some cv->ReadNameSupport.Fields env0(FormerCheckFacts.parameters(ctxNumParams ctx)cv)/\ReadNameSupport.Fields env0(ids m).
Proof.
  intros m cv selected;pose proof(AcceptedNameContext.checked _ _ _(AcceptedNameContext.stored _ _ _ _ _ _ _ accepted cv(nth_error_In _ _ selected)))as support.
  rewrite(index_fields _ _ selected);split;intros e inside;apply ReadNameSupport.raw;eapply AcceptedReadSupport.pi_fields;[exact support| |exact support|].
  - eapply AcceptedReadSupport.first;exact inside.
  - eapply AcceptedReadSupport.skip;exact inside.
Qed.
Theorem support:forall m cv,nth_error cvs m=Some cv->
  ReadNameSupport.Support env0 ctx ids(NestedSemanticData.table data)(FormerCheckFacts.parameters(ctxNumParams ctx)cv).
Proof.
  intros m cv selected;constructor.
  - exact(proj1(former m cv selected)).
  - intros q bound;pose proof(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ accepted context)as names.
    assert(q<length cvs)by(rewrite <-names,length_map in bound;exact bound).
    exact(proj2(former q(nth q cvs InductiveBlocks.defaultCV)(nth_error_nth' _ _ H))).
  - intros q bound fs member;unfold FlatBlockAccessibility.fields,NestedSemanticData.table in member;rewrite map_map in member;change(In fs(map(NestedRetainedSupport.fields ctx)(nth q data[])))in member.
    apply in_map_iff in member as[d[<- inside]];exact(proj1(datum q d inside)).
  - intros q bound j;unfold FlatBlockAccessibility.results,NestedSemanticData.table;rewrite map_map;change(ReadNameSupport.Fields env0(nth j(map(NestedRetainedSupport.indices ctx)(nth q data[]))[])).
    destruct(nth_error(nth q data[])j)as[d|]eqn:selected_d.
    + assert(mapped:nth_error(map(NestedRetainedSupport.indices ctx)(nth q data[]))j=Some(NestedRetainedSupport.indices ctx d))by(rewrite nth_error_map,selected_d;reflexivity).
      rewrite(nth_error_nth _ _ []mapped);exact(proj2(datum q d(nth_error_In _ _ selected_d))).
    + apply nth_error_None in selected_d;rewrite nth_overflow by(rewrite length_map;exact selected_d);intros e inside;contradiction.
Qed.
End Accepted.
End NestedAcceptedSupport.
Print Assumptions NestedAcceptedSupport.support.
