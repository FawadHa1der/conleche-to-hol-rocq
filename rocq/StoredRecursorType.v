(** The actual generated recursor signature denotes its canonical prefix,
    original index telescope and LFP major fibre. Only atomic installed
    former readings and parameter fitting are inputs; all signature and
    specialization equalities are derived from the generator's run. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel BlockParts BlockInstall BlockPositivity BlockRecursor
  OpenTyping FlatPosMono TupleTower HoleMono HoleFrame FlatTeleAcc U4Slots FieldInvariants CtorReturn CrestReading
  RecursiveHypothesis RecursiveSlotModel GeneratedMotiveReading GeneratedMajorReading GeneratedRecursorTypeReading
  PrefixParameterValues SpecializedTelescopeReading.
Import ListNotations.
Unset Implicit Arguments.
Module StoredRecursorType.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono.
Lemma parameters_scoped:forall g c dep,
  majorArgs(nth c(genClasses g)defaultMajor)=genParams g->length(genParams g)=genNumParams g->
  (forall i e,nth_error(genParams g)i=Some e->exists ty,e=EFVar i ty)->genNumParams g<=dep->
  forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped dep a.
Proof.
  intros g c dep ha hl hv hd a hi;rewrite ha in hi;apply In_nth_error in hi as[i hi].
  destruct(hv i a hi)as[ty ->];assert(i<length(genParams g))by(apply nth_error_Some;rewrite hi;discriminate).
  split;cbn[fvarRange bvarBound];lia.
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem signature:forall g c s ty,classGenRecTy g c=Some ty->
  motiveSlot(mkClassRead(genSlots g)[])c=Some s->genNumParams g+s<length(genPrefix g)->
  ConstructorU4Slots.FieldsScoped 0(genPrefix g)->
  majorArgs(nth c(genClasses g)defaultMajor)=genParams g->length(genParams g)=genNumParams g->
  (forall i e,nth_error(genParams g)i=Some e->exists ty,e=EFVar i ty)->
  fvarRange(nth c(genFormerTys g)defaultExpr)=0->bvarBound(nth c(genFormerTys g)defaultExpr)=0->
  forall pds body ids leaf,
  InductiveBlocks.stripPis(genNumParams g)(nth c(genFormerTys g)defaultExpr)=Some(pds,body)->
  InductiveBlocks.stripPis(majorNumIndices(nth c(genClasses g)defaultMajor))body=Some(ids,leaf)->
  forall base u family,
  (forall values,HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0(genPrefix g))values->
    interp cval env phi(HoleMonotonicity.consList values base)(GeneratedMajorReading.namedFormer g c)=
      GeneratedMajorReading.former C M H cval env phi base pds ids u family)->
  (forall values,HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0(genPrefix g))values->
    HoleMonotonicity.SpineFit cval env phi base pds(firstn(genNumParams g)values))->
  interp cval env phi base ty=
  RecursiveHypothesis.piArgs C M H cval env phi base(FlatTelescopeAccessibility.readFields 0(genPrefix g))
    (fun values=>RecursiveHypothesis.piArgs C M H cval env phi(HoleMonotonicity.consList(firstn(genNumParams g)values)base)ids
      (fun ys=>piV(P.app C M(family(firstn(genNumParams g)values))(TupleTowers.tupW C M u ys))
        (fun v=>SpineModel.apps(nth(genNumParams g+s)values(P.pt C M))(ys++[v])))).
Proof.
  intros g c s ty ht hs hpos hpre hargs hparams hvars hfree hbound pds body ids leaf hp hi base u family hconst hfit.
  assert(hsc:forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped(length(genPrefix g))a).
  { apply(parameters_scoped g c(length(genPrefix g))hargs hparams hvars);lia. }
  assert(htail:forall tail,instPisWith(majorArgs(nth c(genClasses g)defaultMajor))(nth c(genFormerTys g)defaultExpr)=Some tail->Scoped(length(genPrefix g))tail).
  { intros tail hh;apply(ConstructorCrestReading.instPisWith_scoped _(nth c(genFormerTys g)defaultExpr)tail _ hsc);[lia|exact hbound|exact hh]. }
  destruct(GeneratedRecursorTypeReading.signature_read C M H cval env phi g c s ty ht hs hpos hpre htail hsc)
    as[fvs[major[hg hread]]].
  unfold ST in hread;unfold ST;rewrite hread.
  apply(RecursiveSlotModel.types_congr C M H cval env phi);intros values hv.
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hv)as hvlen;
    rewrite ConstructorFieldInvariants.readFields_length in hvlen.
  assert(hpv:GeneratedMajorReading.parameterValues C M H cval env phi g c(length(genPrefix g))
      (HoleMonotonicity.consList values base)=firstn(genNumParams g)values).
  { pose proof(PrefixParameterValues.parameters C M H cval env phi g c(length values)hparams hargs hvars values base ltac:(lia)ltac:(lia))as hh.
    rewrite firstn_all,hvlen in hh;exact hh. }
  destruct(GeneratedMotiveReading.genMajor_parts _ _ _ _ _ hg)as[tail[opened[hinst[ho hm]]]].
  assert(hps:InductiveBlocks.stripPis(length(majorArgs(nth c(genClasses g)defaultMajor)))(nth c(genFormerTys g)defaultExpr)=Some(pds,body)).
  { rewrite hargs,hparams;exact hp. }
  pose proof(SpecializedTelescopeReading.closed_specialized_read cval env phi _ _ tail pds body _ ids leaf _ fvs opened
    hsc hfree hbound hps hi hinst ho(HoleMonotonicity.consList values base)base)as hdom.
  change(SpecializedTelescopeReading.Reads cval env phi
    (HoleMonotonicity.consList(GeneratedMajorReading.parameterValues C M H cval env phi g c(length(genPrefix g))(HoleMonotonicity.consList values base))base)
    (HoleMonotonicity.consList values base)ids(FlatTelescopeAccessibility.readFields(length(genPrefix g))(map fvarTypeD fvs)))in hdom.
  rewrite hpv in hdom;apply(SpecializedTelescopeReading.types C M H cval env phi _ _ _ _ hdom);intros ys hy.
  assert(hys:HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList values base)
    (FlatTelescopeAccessibility.readFields(length(genPrefix g))(map fvarTypeD fvs))ys).
  { apply(GeneratedMajorReading.index_fits C M H cval env phi g c _ fvs major hg hsc hfree hbound pds body ids leaf hps hi _ base).
    rewrite hpv;exact hy. }
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hys)as hylen;
    rewrite ConstructorFieldInvariants.readFields_length,length_map in hylen.
  assert(hparam:HoleMonotonicity.SpineFit cval env phi base pds
    (GeneratedMajorReading.parameterValues C M H cval env phi g c(length(genPrefix g))(HoleMonotonicity.consList values base))).
  { rewrite hpv;apply hfit;exact hv. }
  pose proof(GeneratedMajorReading.carrier_read C M H cval env phi g c _ fvs major hg hsc
    (HoleMonotonicity.consList values base)base pds ids u family ys hylen(hconst values hv)hparam ltac:(rewrite hpv;exact hy))as hmaj.
  rewrite hpv in hmaj;unfold ST in hmaj;rewrite hmaj;reflexivity.
Qed.
End Reading.
End StoredRecursorType.
Print Assumptions StoredRecursorType.signature.
