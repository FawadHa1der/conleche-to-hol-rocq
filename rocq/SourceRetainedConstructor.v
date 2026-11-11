(** The exact retained payload and index vector determine the semantic
    constructor call and the graph-recursion fit witness. Proof-valued
    constructors use the same equations; no payload injectivity is needed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity
  OpenTyping HoleMono HoleFrame FlatBlockAccess FlatBlockValues CurriedConstructorInstall CurriedFormerInstall
  SpineModel TupleTower IndexedCtor ConstructorDecoding SourceSpines SourceProjectionTypes.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRetainedConstructor.
Import BlockPositivity OpenTyping.
Section Constructor.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (base:nat->V)(ps:list V).
Local Abbreviation params:=(HoleMonotonicity.consList ps base).
Local Abbreviation carrier:=(AcceptedInductiveValues.carrier C M H cval env phi ctx w u ids params data).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi(length(ctxNames ctx))u ids params).
Theorem value:forall m j datum,nth_error(data m)j=Some datum->forall pds,
  HoleMonotonicity.SpineFit cval env phi base pds ps->forall xs,
  HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx datum)xs->
  forall next nextval theta dep rho ctorName us args,
  SourceProjectionTypes.head nextval next theta ctorName us=
    CurriedConstructorInstallation.curried C M H cval env phi ctx w u ids data base pds m j->
  map(fun a=>interp nextval next theta rho(readAt dep a))args=ps++xs->
  interp nextval next theta rho(readAt dep(mkAppN(EConst ctorName us)args))=IndexedConstructors.injection C M w j xs.
Proof.
  intros m j datum hd pds hp xs hx next nextval theta dep rho ctorName us args he hargs.
  rewrite SourceSpines.reading,SpineModel.interp_apps.
  change(readAt dep(EConst ctorName us))with(EConst ctorName us).
  rewrite SourceProjectionTypes.head_rho,he,map_map,hargs,SpineModel.apps_append.
  etransitivity;[exact(f_equal(fun f=>SpineModel.apps f xs)
    (CurriedConstructorInstallation.curried_app C M H cval env phi ctx w u ids data base pds m j ps hp))|].
  apply(AcceptedInductiveValues.constructor_app C M H cval env phi ctx w u ids params data).
  assert(hfields:nth_error(FlatBlockAccessibility.fields ctx data m)j=Some(FlatBlockAccessibility.normalFields ctx datum)).
  { unfold FlatBlockAccessibility.fields;rewrite nth_error_map,hd;reflexivity. }
  rewrite(nth_error_nth _ _ []hfields);exact hx.
Qed.
Theorem fitted:forall m j datum,nth_error(data m)j=Some datum->forall xs is,
  HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx datum)xs->
  map(interp cval env phi(HoleMonotonicity.consList xs(frame carrier)))(FlatBlockAccessibility.resultIndices ctx datum)=is->
  ConstructorDecoding.Fit C M H cval env phi u frame(FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)
    carrier m(TupleTowers.tupW C M(u m)is)j xs.
Proof.
  intros m j datum hd xs is hx hi.
  assert(hfields:nth_error(FlatBlockAccessibility.fields ctx data m)j=Some(FlatBlockAccessibility.normalFields ctx datum)).
  { unfold FlatBlockAccessibility.fields;rewrite nth_error_map,hd;reflexivity. }
  assert(hresults:nth_error(FlatBlockAccessibility.results ctx data m)j=Some(FlatBlockAccessibility.resultIndices ctx datum)).
  { unfold FlatBlockAccessibility.results;rewrite nth_error_map,hd;reflexivity. }
  split;[apply nth_error_Some;rewrite hfields;discriminate|split].
  - rewrite(nth_error_nth _ _ []hfields);exact hx.
  - rewrite(nth_error_nth _ _ []hresults);unfold IndexedConstructors.indexValue.
    exact(f_equal(TupleTowers.tupW C M(u m))hi).
Qed.
End Constructor.
End SourceRetainedConstructor.
Print Assumptions SourceRetainedConstructor.value.
Print Assumptions SourceRetainedConstructor.fitted.
