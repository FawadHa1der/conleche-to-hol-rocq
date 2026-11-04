(** An actual checked constructor supplies the graph recursor's index
    spine, major membership and decoding witness. The result arguments are
    the original retained expressions, including Prop-valued indices; no
    injectivity of a squashed tuple is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping FlatPosMono HoleMono HoleAcc HoleFrame Access FlatTeleAcc FlatBlockAccess CtorDataExtraction AcceptedCtorReturn
  GeneratedMinorModel GeneratedMinorConclusion IndexedCtor IndexedCtorAccess ConstructorDecoding TupleTower UnionRec.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedConstructorGraph.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Boundary.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Local Abbreviation fields:=(FlatBlockAccessibility.fields ctx data).
Local Abbreviation results:=(FlatBlockAccessibility.results ctx data).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Definition arguments:=GeneratedMinorConclusion.resultArgs C M H cval env phi ctx w u ids params data.
Definition major j xs:=IndexedConstructors.injection C M w j xs.
Definition index m j xs:=TupleTowers.tupW C M(u m)(arguments m j xs).
Hypothesis whnf:WhnfTypeReading cval env phi ops.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis graded:forall m,m<k->forall d,In d(data m)->GradedOn cval env phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis sized:forall m,m<k->forall d,In d(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi w rel
  (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem constructor_boundary:forall p cvs find holes m j d xs env0 cv nf former name sort prop large out sorts recorded,
  blockNestCtx p cvs find=ret(ctx,holes)->m<k->nth_error(data m)j=Some d->
  cv_lparams cv=ctxLps ctx->InductiveBlocks.findNameIdx(ctxNames ctx)name=Some m->
  checkSumCtor ops env0 env name(ctxLps ctx)(ctxNumParams ctx)(length(ids m))sort prop large cv nf former=ret(out,sorts)->
  ConstructorDataExtraction.DatumMatches ops env ctx holes(cv,nf)recorded d->
  HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  HoleMonotonicity.SpineFit cval env phi params(ids m)(arguments m j xs) /\
  major j xs ∈ˢ P.app C M(carrier m)(index m j xs) /\
  ConstructorDecoding.Dec C M H cval env phi w k u indices frame fields results
    (UnionRecursion.tagged C M m(index m j xs)(major j xs))(m,(j,xs)).
Proof.
  intros p cvs find holes m j d xs env0 cv nf former name sort prop large out sorts recorded
    hcontext hm hd hl hmember hctor hdatum hx.
  destruct(AcceptedConstructorReturn.accepted_block_return p cvs find ctx holes hcontext ops env0 env cv nf former
    name m(length(ids m))sort prop large out sorts recorded d hl hmember hctor hdatum)as[ty[hhead harity]].
  assert(hfit:HoleMonotonicity.SpineFit cval env phi params(ids m)(arguments m j xs)).
  { exact(GeneratedMinorModel.result_fits C M H cval env phi ops ctx w u ids params data whnf checked scoped graded
      m j d ty hm hd hhead harity xs hx). }
  assert(hi:index m j xs ∈ˢ indices m)by(exact(MemberHoleFrames.indices_fit C M H cval env phi u ids params m _ hfit)).
  assert(hfields:nth_error(fields m)j=Some(FlatBlockAccessibility.normalFields ctx d)).
  { unfold FlatBlockAccessibility.fields;rewrite nth_error_map,hd;reflexivity. }
  assert(hidx:IndexedConstructors.indexValue C M H cval env phi(u m)(HoleMonotonicity.consList xs(frame carrier))(nth j(results m)[])=index m j xs)by reflexivity.
  split;[exact hfit|split].
  - apply(FlatBlockAccessibility.accepted_constructor_mem C M H cval env phi ops ctx w u ids params data whnf checked scoped graded sized arity
      OccChoice TupleExt TreeMeta m(index m j xs)j(FlatBlockAccessibility.normalFields ctx d)xs hm hi).
    split;[exact hfields|split;assumption].
  - split;[exact hm|exists(index m j xs);split;[exact hi|split;[|reflexivity]]].
    cbn[fst snd];split;[apply nth_error_Some;rewrite hfields;discriminate|split;[rewrite(nth_error_nth _ _ []hfields);exact hx|exact hidx]].
Qed.
End Boundary.
End AcceptedConstructorGraph.
Print Assumptions AcceptedConstructorGraph.constructor_boundary.
