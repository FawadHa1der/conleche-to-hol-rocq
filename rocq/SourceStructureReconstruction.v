(** Reconstruct a structure from its actual fitted constructor payload.
    Weak source comparisons then identify a graded constructor application,
    including proof-valued parameters and fields. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Semantics
  BlockPositivity HoleMono HoleFrame FlatBlockAccess FlatBlockValues IndexedCtor
  CurriedConstructorInstall SpineModel SourceComparisonValues ValueSpineComparison
  SourceProjectionInjection FormerReplacementReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStructureReconstruction.
Section Reconstruction.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Lemma fields:forall w j xs,
  IndexedConstructors.injection C M w j xs<>pt->
  map(fun i=>field(S i)(IndexedConstructors.injection C M w j xs))(seq 0(length xs))=xs.
Proof.
  intros w j xs hn.
  transitivity(map(fun i=>nth i xs pt)(seq 0(length xs)));[|apply FormerReplacementReading.map_seq_nth].
  apply map_ext_in;intros i hi;apply in_seq in hi.
  apply(SourceProjectionInjection.field C M H w j xs i);[lia|intro hz;subst w;exfalso;apply hn;reflexivity].
Qed.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:BlockPositivity.NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (base:nat->V)(pds:list Expr)(m j:nat).
Local Abbreviation constructor:=(CurriedConstructorInstallation.curried C M H cval env phi ctx w u ids data base pds m j).
Theorem application:forall ps payload,
  HoleMonotonicity.SpineFit cval env phi base pds ps->
  HoleMonotonicity.SpineFit cval env phi
    (CurriedConstructorInstallation.frameAt C M H cval env phi ctx w u ids data(HoleMonotonicity.consList ps base))
    (nth j(FlatBlockAccessibility.fields ctx data m)[])payload->
  SpineModel.apps constructor(ps++payload)=IndexedConstructors.injection C M w j payload.
Proof.
  intros ps payload hp hf;rewrite SpineModel.apps_append.
  exact(eq_trans(f_equal(fun f=>SpineModel.apps f payload)
    (CurriedConstructorInstallation.curried_app C M H cval env phi ctx w u ids data base pds m j ps hp))
    (AcceptedInductiveValues.constructor_app C M H cval env phi ctx w u ids(HoleMonotonicity.consList ps base)data m j payload hf)).
Qed.
Theorem compared:forall f args np nf ps payload major,
  f=constructor->
  HoleMonotonicity.SpineFit cval env phi base pds ps->
  HoleMonotonicity.SpineFit cval env phi
    (CurriedConstructorInstallation.frameAt C M H cval env phi ctx w u ids data(HoleMonotonicity.consList ps base))
    (nth j(FlatBlockAccessibility.fields ctx data m)[])payload->
  length payload=nf->major=IndexedConstructors.injection C M w j payload->
  SpineModel.Slots f args->SpineModel.Slots f(ps++payload)->
  SpineModel.apps f args<>pt->major<>pt->
  Forall2 SourceComparisonValues.WeakEq(firstn np args)ps->
  Forall2 SourceComparisonValues.WeakEq(skipn np args)(map(fun i=>field(S i)major)(seq 0 nf))->
  SpineModel.apps f args=major.
Proof.
  intros f args np nf ps payload major hhead hp hf hlen hmajor slots reconstructed hne hmajorNe hparams hfields.
  assert(rebuild:SpineModel.apps f(ps++payload)=major).
  { rewrite hhead,hmajor;exact(application ps payload hp hf). }
  assert(projections:map(fun i=>field(S i)major)(seq 0 nf)=payload).
  { rewrite <-hlen,hmajor;apply fields;rewrite <-hmajor;exact hmajorNe. }
  rewrite projections in hfields.
  assert(compared:Forall2 SourceComparisonValues.WeakEq args(ps++payload)).
  { rewrite <-(firstn_skipn np args);apply Forall2_app;assumption. }
  rewrite <-rebuild.
  exact(ValueSpineComparison.applications args(ps++payload)compared f f(fun _ _=>eq_refl)
    slots reconstructed hne ltac:(rewrite rebuild;exact hmajorNe)).
Qed.
End Reconstruction.
End SourceStructureReconstruction.
Print Assumptions SourceStructureReconstruction.compared.
