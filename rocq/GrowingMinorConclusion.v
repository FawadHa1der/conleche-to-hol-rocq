(** The generated conclusion is read in the constructor environment while
    its graph node and typed result indices use the positivity model.
    Only the named constructor application uses the newly added binding. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono HoleFrame FlatBlockAccess IndexedCtor
  GeneratedMinorReading GeneratedMinorConclusion GeneratedMajorReading RecursiveMinor FlatRecursor TupleTower TupleProjection.
Import ListNotations.
Unset Implicit Arguments.
Module GrowingMinorConclusion.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(phi:Name->nat)
  (ctx:NestCtx)(w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FlatBlockAccessibility.CtorDatum).
Theorem bound_read:forall g c x dep fvs res position,
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->Scoped dep(ctorDeclared x)->
  motiveSlot(mkClassRead(genSlots g)[])c=Some position->genNumParams g+position<dep->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped dep a)->
  forall m j values xs prior base motives,length values=dep->length xs=ctorNumFields x->
  motives m=nth(genNumParams g+position)values(P.pt C M)->
  GeneratedMinorConclusion.indices C M H cval' env' phi g c dep(ctorNumFields x)res
    (HoleMonotonicity.consList xs(HoleMonotonicity.consList values base))=
    GeneratedMinorConclusion.resultArgs C M H cval env phi ctx w u ids params data m j xs->
  HoleMonotonicity.SpineFit cval env phi params(ids m)(GeneratedMinorConclusion.resultArgs C M H cval env phi ctx w u ids params data m j xs)->
  (u m=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi params(ids m)))->
  SpineModel.apps(interp cval' env' phi(HoleMonotonicity.consList values base)
    (EConst(cv_name(ctorVal x))(majorLevels(nth c(genClasses g)defaultMajor))))
    (GeneratedMajorReading.parameterValues C M H cval' env' phi g c dep(HoleMonotonicity.consList values base)++xs)=
      IndexedConstructors.injection C M w j xs->
  interp cval' env' phi(HoleMonotonicity.consList prior(HoleMonotonicity.consList xs(HoleMonotonicity.consList values base)))
    (readAt(dep+ctorNumFields x+length prior)(GeneratedMinorReading.conclusion g c x fvs res))=
  FlatRecursor.bound C M H ids motives(RecursiveMinor.node C M H cval env phi ctx w u ids params data m j xs).
Proof.
  intros g c x dep fvs res position ho hd hs hp ha m j values xs prior base motives hv hx hm hi hf hprop hc.
  unfold ST in hi,hf,hc|-*.
  rewrite(GeneratedMinorConclusion.read C M H cval' env' phi g c x dep fvs res position ho hd hs hp ha values xs prior base hv hx),hi,<-hm,hc.
  unfold RecursiveMinor.node;rewrite FlatRecursor.bound_tagged;unfold FlatRecursor.motive,IndexedConstructors.indexValue.
  fold(GeneratedMinorConclusion.resultArgs C M H cval env phi ctx w u ids params data m j xs).
  change(SpineModel.apps(motives m)(GeneratedMinorConclusion.resultArgs C M H cval env phi ctx w u ids params data m j xs++[IndexedConstructors.injection C M w j xs])=
    SpineModel.apps(motives m)(TupleTowers.projList C M(length(ids m))(TupleTowers.tupW C M(u m)(GeneratedMinorConclusion.resultArgs C M H cval env phi ctx w u ids params data m j xs))++[IndexedConstructors.injection C M w j xs])).
  rewrite(TupleProjection.projList_tupW C M H(u m)(length(ids m))
    (TupleTowers.teleOfFields C M H cval env phi params(ids m))_ hprop);[reflexivity|apply TupleTowers.fitsS_fields;exact hf].
Qed.
End Reading.
End GrowingMinorConclusion.
Print Assumptions GrowingMinorConclusion.bound_read.
