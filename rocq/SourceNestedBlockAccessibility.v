(** Arbitrary nested root constructor data construct the accessible
    indexed LFP operator. Full PosD telescope accessibility, actual U4 and
    result-index guards produce its finite common support. The contextual
    typing and field universe bounds are kept explicit for the accepted
    declaration bridge; neither FitAcc nor an LFP closure is a premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping HoleMono HoleAcc HoleFrame TupleTower FlatTeleAcc FieldWalkFacts FieldInvariants
  SourceFrame SourceClaims SourceFramedReading SourceVariableBindings SourceOpenBindings ParameterContextBridge
  NestedPosDeriv NestedPosShape SourceNestedReading NestedMonoMotive NestedTelescopeAcc NestedRootData
  NestedRootConstructorSupport IndexedSupportAssembly IndexedCtor IndexedCtorAccess CtorReturn.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedBlockAccessibility.
Import BlockInstallation BlockPositivity OpenTyping.
Section Model.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list NestedRootData.Datum)(holes vars:list Expr).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Definition fields m:=map(fun d=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d))(data m).
Definition results m:=map(fun d=>map(readAt(hiAt ctx 0+NestedRootData.arity d))(getAppArgs(NestedRootData.result d)))(data m).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis depth:length vars=hiAt ctx 0.
Hypothesis bindings:SourceOpenBindings.Bound vars.
Hypothesis satisfied:NestedMonoMotive.Satisfied env model phi vars rel.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->NestedRootData.Checked ops env ctx holes d.
Hypothesis known:forall m,m<k->forall d,In d(data m)->SourceVariableBindings.Known vars(NestedRootData.crest d).
Hypothesis annotated:forall m,m<k->forall d,In d(data m)->
  ParameterContextBridge.FramedType cval env phi(SourceVariableBindings.ContextOf vars)(hiAt ctx 0)(NestedRootData.crest d).
Hypothesis sized:forall m,m<k->forall d,In d(data m)->
  FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi w rel(FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)).
Hypothesis accessible:forall n cur kinds fs res trees,
  NestedPositivity.PosD ops env ctx(NestedPositivity.tele[](hiAt ctx 0)n 0 cur kinds fs res)trees->
  NestedTelescopeAcc.Telescope C M H env model phi ctx w[](hiAt ctx 0)cur fs.
Theorem constructor_support:forall m j,m<k->j<length(fields m)->
  exists A,HoleAccessibility.SmallAt C M w A/\IndexedSupportAssembly.Constructor C M H cval env phi w k u ids params fields m j A.
Proof.
  intros m j member ctor;unfold fields in ctor;rewrite length_map in ctor.
  set(d:=nth j(data m)NestedRootData.default).
  assert(inside:In d(data m))by(apply nth_In;exact ctor).
  destruct(checked m member d inside)as[unique[crest_run[ty[sv[trees[infer[sort[deriv[unused[head guard]]]]]]]]]].
  destruct(NestedRootConstructorSupport.constructor C M H env model phi ops ctx w u ids params normal arity
    vars depth bindings satisfied(NestedRootData.arity d)(NestedRootData.crest d)(NestedRootData.kinds d)
    (NestedRootData.fields d)(NestedRootData.result d)trees deriv ltac:(unfold ConstructorFieldWalk.U4;rewrite unused;reflexivity)(known m member d inside)(annotated m member d inside)
    (accessible _ _ _ _ _ _ deriv)(sized m member d inside))as[A[small support]].
  exists A;split;[exact small|].
  intros X candidate fs xs selected fit.
  assert(equal:fs=FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d)).
  { pose proof(map_nth(fun a=>FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields a))
      (data m)NestedRootData.default j)as mapped.
    cbn beta in mapped;fold d in mapped;rewrite <-mapped;apply eq_sym;apply nth_error_nth;exact selected. }
  subst fs;exact(support X candidate xs fit).
Qed.
Theorem result_agreement:forall m j,m<k->j<length(fields m)->forall X Y,
  Tuples.InTupleSpace C M w k indices X->Tuples.InTupleSpace C M w k indices Y->forall xs,
  HoleMonotonicity.SpineFit cval env phi(frame X)(nth j(fields m)[])xs->
  HoleMonotonicity.SpineFit cval env phi(frame Y)(nth j(fields m)[])xs->forall e,In e(nth j(results m)[])->
  interp cval env phi(HoleMonotonicity.consList xs(frame X))e=interp cval env phi(HoleMonotonicity.consList xs(frame Y))e.
Proof.
  intros m j member ctor X Y candidate candidate' xs fit fit' e selected.
  unfold fields in ctor;rewrite length_map in ctor.
  set(d:=nth j(data m)NestedRootData.default).
  assert(inside:In d(data m))by(apply nth_In;exact ctor).
  destruct(checked m member d inside)as[unique[crest_run[ty[sv[trees[infer[sort[deriv[unused[head guard]]]]]]]]]].
  pose proof(NestedPosShape.telescope ops env ctx(SourceNestedReading.normal_frame env model phi ops normal)_ _ deriv)as shape.
  cbn[NestedPosShape.TelescopeOutput]in shape;rewrite Nat.add_0_r in shape.
  destruct(shape(proj1(annotated m member d inside)))as[frames[rest[count length]]].
  assert(found:nth_error(data m)j=Some d)by(apply nth_error_nth';exact ctor).
  assert(recorded:nth_error(results m)j=Some(map(readAt(hiAt ctx 0+NestedRootData.arity d))(getAppArgs(NestedRootData.result d)))).
  { unfold results;rewrite nth_error_map,found;reflexivity. }
  rewrite(nth_error_nth _ _ []recorded)in selected.
  apply in_map_iff in selected as[a[<- selected]].
  eapply(ConstructorReturnReading.return_guard_agree C M H cval env phi ctx(NestedRootData.arity d)(NestedRootData.result d)
    (SourceFramedReading.scope _ _ rest)guard);[|exact selected].
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ fit)as size.
  assert(recorded_fields:nth_error(fields m)j=Some(FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d))).
  { unfold fields;rewrite nth_error_map,found;reflexivity. }
  rewrite(nth_error_nth _ _ []recorded_fields)in size.
  rewrite ConstructorFieldInvariants.readFields_length in size;lia.
Qed.
Theorem fit_accessible:exists A,HoleAccessibility.SmallAt C M w A/\
  IndexedConstructorAccess.FitAcc C M H cval env phi w k u indices frame fields results A.
Proof.
  exact(IndexedSupportAssembly.finite_accessible C M H cval env phi w k u ids params fields results result_agreement constructor_support).
Qed.
Theorem fields_bound:forall X,Tuples.InTupleSpace C M w k indices X->forall m,m<k->forall fs,In fs(fields m)->
  w<>0->TupleTowers.BoundS C M w(TupleTowers.teleOfFields C M H cval env phi(frame X)fs).
Proof.
  intros X candidate m member fs selected positive;unfold fields in selected;apply in_map_iff in selected as[d[<- inside]].
  exact(sized m member d inside(frame X)(frame X)(MemberHoleFrames.accRel_refl C M H cval env phi w k u ids params X candidate)positive).
Qed.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem operator_closed:exists l,Tuples.IsClosedTuple C M w k indices
  (IndexedConstructors.operator C M H cval env phi w u indices frame fields results)l.
Proof.
  destruct fit_accessible as[A[small supports]].
  exact(IndexedConstructorAccess.fitAcc_closed C M H cval env phi w k u indices frame fields results TupleExt TreeMeta A small supports fields_bound).
Qed.
Theorem constructor_mem:forall m t j fs xs,m<k->P.mem C t(indices m)->
  IndexedConstructorAccess.FitsAt C M H cval env phi u frame fields results
    (IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results)m t j fs xs->
  P.mem C(IndexedConstructors.injection C M w j xs)
    (P.app C M(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results m)t).
Proof.
  destruct fit_accessible as[A[small supports]].
  exact(IndexedConstructorAccess.constructor_mem_accessible_carrier C M H cval env phi w k u indices frame fields results TupleExt TreeMeta A small supports fields_bound).
Qed.
End Model.
End SourceNestedBlockAccessibility.
Print Assumptions SourceNestedBlockAccessibility.operator_closed.
