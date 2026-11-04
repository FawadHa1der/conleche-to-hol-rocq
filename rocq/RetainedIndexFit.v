(** The typed retained constructor residue supplies the actual index
    telescope fit used by indexed singleton decoding. This follows from
    positivity normalization and derived member-hole typing, even when the
    constructor payload is squashed at universe zero. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple TupleTower Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleFrame FieldWalkFacts FieldInvariants CtorReturn
  FlatTeleAcc FlatBlockAccess IndexedCtor ConstructorReturnTyping.
Import ListNotations.
Unset Implicit Arguments.
Module RetainedIndexFit.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono ConstructorFieldWalk.
Section Index.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame
  (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)).
Theorem spine_fit:WhnfTypeReading cval env phi ops->forall m d ty,m<k->
  FlatBlockAccessibility.DatumChecked ops env ctx d->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  TypeAt cval env phi(frame carrier)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  getAppFn(FlatBlockAccessibility.datumResult d)=EFVar(ctxNumParams ctx+m)ty->
  length(getAppArgs(FlatBlockAccessibility.datumResult d))=length(ids m)->
  forall xs,HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  HoleMonotonicity.SpineFit cval env phi params(ids m)
    (map(interp cval env phi(HoleMonotonicity.consList xs(frame carrier)))(FlatBlockAccessibility.resultIndices ctx d)).
Proof.
  intros hwh m d ty hm[hdr hguards]hscope htyped hh har xs hfit.
  pose proof(ConstructorReturnTyping.fieldsD_tail_type C M H cval env phi ops ctx[]hwh
    (FlatBlockAccessibility.datumN d)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)(FlatBlockAccessibility.datumKinds d)
    (FlatBlockAccessibility.datumInputs d)(FlatBlockAccessibility.datumNormals d)(FlatBlockAccessibility.datumResult d)
    hdr hscope(frame carrier)htyped xs hfit)as htail.
  assert(hlen:length xs=FlatBlockAccessibility.datumN d).
  { pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hfit)as hl.
    unfold FlatBlockAccessibility.normalFields in hl;rewrite ConstructorFieldInvariants.readFields_length in hl.
    destruct(fieldsD_lengths _ _ _ _ _ _ _ _ _ _ _ hdr)as[_[_ hn]];lia. }
  assert(hdep:hiAt ctx 0=ctxNumParams ctx+k)by(unfold hiAt;lia).
  unfold FlatBlockAccessibility.resultIndices;rewrite hdep;rewrite hdep in htail.
  exact(ConstructorReturnTyping.member_return_fit C M H cval env phi w(ctxNumParams ctx)k(FlatBlockAccessibility.datumN d)
    u ids params carrier m(FlatBlockAccessibility.datumResult d)ty xs(Tuples.lfpTuple_mem C M H _ _ _ _)hm hlen hh har htail).
Qed.
Theorem tuple_fit:WhnfTypeReading cval env phi ops->forall m d ty,m<k->
  FlatBlockAccessibility.DatumChecked ops env ctx d->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  TypeAt cval env phi(frame carrier)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  getAppFn(FlatBlockAccessibility.datumResult d)=EFVar(ctxNumParams ctx+m)ty->
  length(getAppArgs(FlatBlockAccessibility.datumResult d))=length(ids m)->
  forall xs,HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  TupleTowers.FitsS C(TupleTowers.teleOfFields C M H cval env phi params(ids m))
    (map(interp cval env phi(HoleMonotonicity.consList xs(frame carrier)))(FlatBlockAccessibility.resultIndices ctx d)).
Proof.
  intros;apply(proj2(TupleTowers.fitsS_fields C M H cval env phi _ _ _));eapply spine_fit;eauto.
Qed.
End Index.
End RetainedIndexFit.
Print Assumptions RetainedIndexFit.tuple_fit.
