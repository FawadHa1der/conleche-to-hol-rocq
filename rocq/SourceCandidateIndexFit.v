(** Actual retained constructor results fit the dependent index telescope
    at every candidate tuple, not only at the least fixed point. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple TupleTower Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleFrame FieldWalkFacts FieldInvariants CtorReturn
  FlatTeleAcc FlatBlockAccess IndexedCtor ConstructorReturnTyping SourceClaims SourceFramedReading SourceTelescopeReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCandidateIndexFit.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono ConstructorFieldWalk.
Section Index.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Theorem spine_fit:(forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf)->forall X,Tuples.InTupleSpace C M w k indices X->forall m d ty,m<k->
  FlatBlockAccessibility.DatumChecked ops env ctx d->
  SourceFramedReading.At env model phi(frame X)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  getAppFn(FlatBlockAccessibility.datumResult d)=EFVar(ctxNumParams ctx+m)ty->
  length(getAppArgs(FlatBlockAccessibility.datumResult d))=length(ids m)->
  forall xs,HoleMonotonicity.SpineFit cval env phi(frame X)(FlatBlockAccessibility.normalFields ctx d)xs->
  HoleMonotonicity.SpineFit cval env phi params(ids m)
    (map(interp cval env phi(HoleMonotonicity.consList xs(frame X)))(FlatBlockAccessibility.resultIndices ctx d)).
Proof.
  intros hwh X hX m d ty hm[hdr hguards]htyped hh har xs hfit.
  pose proof(SourceTelescopeReading.tail C M H env model phi ops hwh ctx[]
    (FlatBlockAccessibility.datumN d)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)(FlatBlockAccessibility.datumKinds d)
    (FlatBlockAccessibility.datumInputs d)(FlatBlockAccessibility.datumNormals d)(FlatBlockAccessibility.datumResult d)
    hdr(frame X)htyped xs hfit)as htailAt.
  pose proof(SourceFramedReading.at_type env model phi _ _ _ htailAt)as htail.
  assert(hlen:length xs=FlatBlockAccessibility.datumN d).
  { pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hfit)as hl.
    unfold FlatBlockAccessibility.normalFields in hl;rewrite ConstructorFieldInvariants.readFields_length in hl.
    destruct(fieldsD_lengths _ _ _ _ _ _ _ _ _ _ _ hdr)as[_[_ hn]];lia. }
  assert(hdep:hiAt ctx 0=ctxNumParams ctx+k)by(unfold hiAt;lia).
  unfold FlatBlockAccessibility.resultIndices;rewrite hdep;rewrite hdep in htail.
  exact(ConstructorReturnTyping.member_return_fit C M H cval env phi w(ctxNumParams ctx)k(FlatBlockAccessibility.datumN d)
    u ids params X m(FlatBlockAccessibility.datumResult d)ty xs hX hm hlen hh har htail).
Qed.
Theorem tuple_fit:(forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf)->forall X,Tuples.InTupleSpace C M w k indices X->forall m d ty,m<k->
  FlatBlockAccessibility.DatumChecked ops env ctx d->
  SourceFramedReading.At env model phi(frame X)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  getAppFn(FlatBlockAccessibility.datumResult d)=EFVar(ctxNumParams ctx+m)ty->
  length(getAppArgs(FlatBlockAccessibility.datumResult d))=length(ids m)->
  forall xs,HoleMonotonicity.SpineFit cval env phi(frame X)(FlatBlockAccessibility.normalFields ctx d)xs->
  TupleTowers.FitsS C(TupleTowers.teleOfFields C M H cval env phi params(ids m))
    (map(interp cval env phi(HoleMonotonicity.consList xs(frame X)))(FlatBlockAccessibility.resultIndices ctx d)).
Proof.
  intros;apply(proj2(TupleTowers.fitsS_fields C M H cval env phi _ _ _));eapply spine_fit;eauto.
Qed.
End Index.
End SourceCandidateIndexFit.
Print Assumptions SourceCandidateIndexFit.tuple_fit.
