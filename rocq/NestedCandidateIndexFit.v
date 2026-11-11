(** Full PosD retained constructor results fit the dependent member
    index telescope at every candidate tuple. This derives the index
    argument guard from the actual typed residual, including Prop cases. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple TupleTower Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleFrame FieldInvariants CtorReturn
  FlatTeleAcc IndexedCtor ConstructorReturnTyping SourceClaims SourceFramedReading NestedRootData
  NestedPosDeriv NestedPosShape SourceNestedReading SourceNestedTelescope.
Import ListNotations.
Unset Implicit Arguments.
Module NestedCandidateIndexFit.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Index.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(holes:list Expr).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf.
Theorem spine_fit:forall X,Tuples.InTupleSpace C M w k indices X->forall m d ty,m<k->
  NestedRootData.Checked ops env ctx holes d->
  SourceFramedReading.At env model phi(frame X)(hiAt ctx 0)(NestedRootData.crest d)->
  getAppFn(NestedRootData.result d)=EFVar(ctxNumParams ctx+m)ty->
  length(getAppArgs(NestedRootData.result d))=length(ids m)->
  forall xs,HoleMonotonicity.SpineFit cval env phi(frame X)(FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d))xs->
  HoleMonotonicity.SpineFit cval env phi params(ids m)
    (map(interp cval env phi(HoleMonotonicity.consList xs(frame X)))
      (map(readAt(hiAt ctx 0+NestedRootData.arity d))(getAppArgs(NestedRootData.result d)))).
Proof.
  intros X candidate m d ty member checked reading head arity xs fit.
  destruct checked as[unique[crest[t[sv[trees[infer[sort[deriv guards]]]]]]]].
  pose proof(SourceNestedTelescope.tail C M H env model phi ops ctx normal _ _ deriv)as tail.
  cbn[SourceNestedTelescope.TailReading]in tail;rewrite Nat.add_0_r in tail.
  pose proof(SourceFramedReading.at_type env model phi _ _ _(tail _ reading xs fit))as typed.
  assert(count:length xs=NestedRootData.arity d).
  { pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ fit)as len.
    rewrite ConstructorFieldInvariants.readFields_length in len.
    pose proof(NestedPosShape.telescope ops env ctx(SourceNestedReading.normal_frame env model phi ops normal)_ _ deriv)as shape.
    cbn[NestedPosShape.TelescopeOutput]in shape;rewrite Nat.add_0_r in shape.
    destruct(shape(SourceNestedReading.at_frame env model phi _ _ _ reading))as[frames[resultframe[kinds fields]]];lia. }
  assert(depth:hiAt ctx 0=ctxNumParams ctx+k)by(unfold hiAt;lia).
  rewrite depth;rewrite depth in typed.
  exact(ConstructorReturnTyping.member_return_fit C M H cval env phi w(ctxNumParams ctx)k(NestedRootData.arity d)
    u ids params X m(NestedRootData.result d)ty xs candidate member count head arity typed).
Qed.
End Index.
End NestedCandidateIndexFit.
Print Assumptions NestedCandidateIndexFit.spine_fit.
