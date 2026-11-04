(** The generated recursor signature has an outer telescope read in the
    constructor model and an index/major body in the frozen earlier model.
    This matches FrozenBlockRecursor.type exactly, without moving checker
    calls or requiring constructor names to exist before installation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono U4Slots FlatTeleAcc
  HoleMono TupleTower RecursiveHypothesis RecursiveSlotModel GeneratedMajorReading
  InductiveValueTransfer MinorTypeTransfer FrozenFormerReading StoredRecursorType.
Import ListNotations.
Unset Implicit Arguments.
Module GrowingStoredRecursorType.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(phi:Name->nat).
Theorem signature:forall g c s ty,classGenRecTy g c=Some ty->
  motiveSlot(mkClassRead(genSlots g)[])c=Some s->genNumParams g+s<length(genPrefix g)->
  ConstructorU4Slots.FieldsScoped 0(genPrefix g)->
  majorArgs(nth c(genClasses g)defaultMajor)=genParams g->length(genParams g)=genNumParams g->
  (forall i e,nth_error(genParams g)i=Some e->exists ty,e=EFVar i ty)->
  fvarRange(nth c(genFormerTys g)defaultExpr)=0->bvarBound(nth c(genFormerTys g)defaultExpr)=0->
  forall pds body ids leaf,
  InductiveBlocks.stripPis(genNumParams g)(nth c(genFormerTys g)defaultExpr)=Some(pds,body)->
  InductiveBlocks.stripPis(majorNumIndices(nth c(genClasses g)defaultMajor))body=Some(ids,leaf)->
  InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi pds->
  InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi ids->
  forall base u family,
  (forall values,HoleMonotonicity.SpineFit cval' env' phi base(FlatTelescopeAccessibility.readFields 0(genPrefix g))values->
    interp cval' env' phi(HoleMonotonicity.consList values base)(GeneratedMajorReading.namedFormer g c)=
      GeneratedMajorReading.former C M H cval env phi base pds ids u family)->
  (forall values,HoleMonotonicity.SpineFit cval' env' phi base(FlatTelescopeAccessibility.readFields 0(genPrefix g))values->
    HoleMonotonicity.SpineFit cval env phi base pds(firstn(genNumParams g)values))->
  interp cval' env' phi base ty=
  RecursiveHypothesis.piArgs C M H cval' env' phi base(FlatTelescopeAccessibility.readFields 0(genPrefix g))
    (fun values=>RecursiveHypothesis.piArgs C M H cval env phi(HoleMonotonicity.consList(firstn(genNumParams g)values)base)ids
      (fun ys=>piV(P.app C M(family(firstn(genNumParams g)values))(TupleTowers.tupW C M u ys))
        (fun v=>SpineModel.apps(nth(genNumParams g+s)values(P.pt C M))(ys++[v])))).
Proof.
  intros g c s ty ht hs hpos hpre hargs hparams hvars hfree hbound pds body ids leaf hp hi hpds hids base u family hconst hfit.
  transitivity(RecursiveHypothesis.piArgs C M H cval' env' phi base(FlatTelescopeAccessibility.readFields 0(genPrefix g))
    (fun values=>RecursiveHypothesis.piArgs C M H cval' env' phi(HoleMonotonicity.consList(firstn(genNumParams g)values)base)ids
      (fun ys=>piV(P.app C M(family(firstn(genNumParams g)values))(TupleTowers.tupW C M u ys))
        (fun v=>SpineModel.apps(nth(genNumParams g+s)values(P.pt C M))(ys++[v]))))).
  - apply(StoredRecursorType.signature C M H cval' env' phi g c s ty ht hs hpos hpre hargs hparams hvars
      hfree hbound pds body ids leaf hp hi base u family).
    + intros values hv;unfold ST in hconst|-*;rewrite(hconst values hv);apply FrozenFormerReading.transfer;assumption.
    + intros values hv;apply(InductiveValueTransfer.spineFit_transfer C M H cval cval' env env' phi phi pds hpds
        _ base base(fun _=>eq_refl));exact(hfit values hv).
  - apply(RecursiveSlotModel.types_congr C M H cval' env' phi);intros values hv;symmetry.
    apply(MinorTypeTransfer.piArgs C M H cval cval' env env' phi phi ids hids).
    + intro;reflexivity.
    + intros;reflexivity.
Qed.
End Reading.
End GrowingStoredRecursorType.
Print Assumptions GrowingStoredRecursorType.signature.
