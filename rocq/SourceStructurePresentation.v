(** Recover the actual constructor payload from membership in a saturated
    structure former. The same recovered parameter fit supplies the
    contextual annotation and size checks for the carrier cover theorem. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FlatBlockAccess
  CurriedFormerInstall SpineModel TupleTower ConstructorDecoding IndexedCtor Access HoleAcc
  SourceClaims SourceFramedReading SourceCarrierShape SourceStructureFormer.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStructurePresentation.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Presentation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem presentation:forall base pds m args,
  m<k->ids m=[]->length args=length pds->
  (HoleMonotonicity.SpineFit cval env phi base pds args->forall r d,r<k->In d(data r)->
    SourceFramedReading.On env model phi(MemberHoleFrames.accRel C M H cval env phi w k u ids(HoleMonotonicity.consList args base))
      (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d))->
  (HoleMonotonicity.SpineFit cval env phi base pds args->forall r d,r<k->In d(data r)->
    FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi w
      (MemberHoleFrames.accRel C M H cval env phi w k u ids(HoleMonotonicity.consList args base))
      (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)))->
  IsTy(SpineModel.apps(CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m)args)->
  forall x,x ∈ˢ SpineModel.apps(CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m)args->
  HoleMonotonicity.SpineFit cval env phi base pds args /\exists j xs,
    ConstructorDecoding.Fit C M H cval env phi u
      (MemberHoleFrames.frame C M H cval env phi k u ids(HoleMonotonicity.consList args base))
      (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)
      (CurriedFormerInstallation.carrierAt C M H cval env phi ctx w u ids data(HoleMonotonicity.consList args base))
      m(TupleTowers.tupW C M(u m)[])j xs /\
    x=IndexedConstructors.injection C M w j xs.
Proof.
  intros base pds m args hm hidx hlen annotated sized hty x hx.
  destruct(SourceStructureFormer.saturated C M H cval env phi ctx w u ids data base pds m args hidx hlen hty x hx)as[hfit hmem].
  split;[exact hfit|].
  apply(SourceCarrierShape.presentation C M H env model phi ops ctx w u ids(HoleMonotonicity.consList args base)data
    normal checked(fun r hr d hd=>annotated hfit r d hr hd)(fun r hr d hd=>sized hfit r d hr hd)
    arity OccChoice TupleExt TreeMeta m(TupleTowers.tupW C M(u m)[])x hm).
  - apply(MemberHoleFrames.indices_fit C M H cval env phi u ids(HoleMonotonicity.consList args base)m[]);rewrite hidx;exact I.
  - exact hmem.
Qed.
End Presentation.
End SourceStructurePresentation.
Print Assumptions SourceStructurePresentation.presentation.
