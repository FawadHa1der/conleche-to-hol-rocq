(** Constructor values of a full nested LFP inhabit their checked source
    crests and original declared bodies. The generic operator laws here
    are mathematical inputs; the accepted bridge derives them from the
    complete positivity and absolute-sort checks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping HoleMono HoleFrame IndexedCtor InductiveValues
  FlatTeleAcc FieldInvariants CtorReturn ConstructorReturnTyping FormerReplacementReading DeclaredCrestReading
  SourceClaims SourceFramedReading SourceNestedReading SourceNestedTelescope NestedPosDeriv NestedPosShape
  NestedRootData SourceNestedBlockAccessibility.
Import ListNotations.
Unset Implicit Arguments.
Module NestedConstructorTyping.
Import BlockInstallation BlockPositivity OpenTyping.
Section Model.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list NestedRootData.Datum)(holes:list Expr).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation fields:=(SourceNestedBlockAccessibility.fields ctx data).
Local Abbreviation results:=(SourceNestedBlockAccessibility.results ctx data).
Local Abbreviation op:=(IndexedConstructors.operator C M H cval env phi w u indices frame fields results).
Definition carrier:=IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results.
Definition constructor:=InductiveValues.constructorValue C M H cval env phi w k u indices frame fields results.
Definition normalFields d:=FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d).
Definition resultIndices d:=map(readAt(hiAt ctx 0+NestedRootData.arity d))(getAppArgs(NestedRootData.result d)).
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->NestedRootData.Checked ops env ctx holes d.
Hypothesis annotated:forall m,m<k->forall d,In d(data m)->
  SourceFramedReading.At env model phi(frame carrier)(hiAt ctx 0)(NestedRootData.crest d).
Hypothesis closed:exists l,Tuples.IsClosedTuple C M w k indices op l.
Hypothesis monotone:Tuples.MonoTuple C M w k indices op.
Hypothesis maps:Tuples.MapsTuple C M w k indices op.
Theorem crest_fit:forall m j d ty,m<k->nth_error(data m)j=Some d->
  getAppFn(NestedRootData.result d)=EFVar(ctxNumParams ctx+m)ty->
  (forall xs,HoleMonotonicity.SpineFit cval env phi(frame carrier)(normalFields d)xs->
    HoleMonotonicity.SpineFit cval env phi params(ids m)
      (map(interp cval env phi(HoleMonotonicity.consList xs(frame carrier)))(resultIndices d)))->
  constructor m j ∈ interp cval env phi(frame carrier)(readAt(hiAt ctx 0)(NestedRootData.crest d)).
Proof.
  intros m j d ty member found head fits.
  assert(inside:In d(data m))by(eapply nth_error_In;exact found).
  assert(fs:nth j(fields m)[]=normalFields d).
  { apply nth_error_nth;unfold SourceNestedBlockAccessibility.fields;rewrite nth_error_map,found;reflexivity. }
  assert(res:nth j(results m)[]=resultIndices d).
  { apply nth_error_nth;unfold SourceNestedBlockAccessibility.results;rewrite nth_error_map,found;reflexivity. }
  assert(ctor:j<length(fields m)).
  { unfold SourceNestedBlockAccessibility.fields;rewrite length_map;apply nth_error_Some;rewrite found;discriminate. }
  pose proof(InductiveValues.constructorValue_mem C M H cval env phi w k u indices frame fields results
    closed monotone maps m j member ctor)as typed.
  assert(indexed:forall xs,HoleMonotonicity.SpineFit cval env phi(frame carrier)(nth j(fields m)[])xs->
    IndexedConstructors.indexValue C M H cval env phi(u m)(HoleMonotonicity.consList xs(frame carrier))(nth j(results m)[])∈indices m).
  { intros xs fit;rewrite fs in fit;rewrite res;apply(MemberHoleFrames.indices_fit C M H cval env phi u ids params);apply fits;exact fit. }
  specialize(typed indexed).
  change(constructor m j∈InductiveValues.piFields C M H cval env phi(frame carrier)(nth j(fields m)[])
    (fun rho=>P.app C M(carrier m)(IndexedConstructors.indexValue C M H cval env phi(u m)rho(nth j(results m)[]))))in typed.
  rewrite fs,res in typed.
  destruct(checked m member d inside)as[unique[crest[ti[sv[trees[infer[sort[deriv rest]]]]]]]].
  pose proof(annotated m member d inside)as reading.
  assert(depth:hiAt ctx 0=ctxNumParams ctx+k)by(unfold hiAt;lia).
  rewrite depth in deriv,reading.
  pose proof(SourceNestedTelescope.constructor_type C M H env model phi ops ctx normal []
    (ctxNumParams ctx)k(NestedRootData.arity d)(NestedRootData.crest d)(NestedRootData.kinds d)(NestedRootData.fields d)
    (NestedRootData.result d)trees deriv u ids params carrier m ty member head reading)as equal.
  unfold normalFields,resultIndices in fits;rewrite depth in fits;specialize(equal fits).
  unfold normalFields,resultIndices in typed;rewrite depth in typed|-*.
  exact(eq_ind_r(fun t=>P.mem C(constructor m j)t)typed equal).
Qed.
Theorem crest:forall m j d ty,m<k->nth_error(data m)j=Some d->
  getAppFn(NestedRootData.result d)=EFVar(ctxNumParams ctx+m)ty->
  length(getAppArgs(NestedRootData.result d))=length(ids m)->
  constructor m j∈interp cval env phi(frame carrier)(readAt(hiAt ctx 0)(NestedRootData.crest d)).
Proof.
  intros m j d ty member found head arity;apply(crest_fit m j d ty member found head);intros xs fit.
  assert(inside:In d(data m))by(eapply nth_error_In;exact found).
  destruct(checked m member d inside)as[unique[crest_run[ti[sv[trees[infer[sort[deriv rest]]]]]]]].
  pose proof(annotated m member d inside)as reading.
  pose proof(SourceNestedTelescope.tail C M H env model phi ops ctx normal _ _ deriv)as tail.
  cbn[SourceNestedTelescope.TailReading]in tail;rewrite Nat.add_0_r in tail.
  pose proof(SourceFramedReading.at_type env model phi _ _ _(tail(frame carrier)reading xs fit))as typed.
  assert(count:length xs=NestedRootData.arity d).
  { pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi(normalFields d)(frame carrier)xs fit)as size.
    unfold normalFields in size;rewrite ConstructorFieldInvariants.readFields_length in size.
    pose proof(NestedPosShape.telescope ops env ctx(SourceNestedReading.normal_frame env model phi ops normal)_ _ deriv)as shape.
    cbn[NestedPosShape.TelescopeOutput]in shape;rewrite Nat.add_0_r in shape.
    destruct(shape(SourceNestedReading.at_frame env model phi _ _ _ reading))as[frames[result[kinds fields_count]]];lia. }
  assert(depth:hiAt ctx 0=ctxNumParams ctx+k)by(unfold hiAt;lia).
  unfold resultIndices;rewrite depth;rewrite depth in typed.
  exact(ConstructorReturnTyping.member_return_fit C M H cval env phi w(ctxNumParams ctx)k(NestedRootData.arity d)u ids params carrier m
    (NestedRootData.result d)ty xs(Tuples.lfpTuple_mem C M H _ _ _ _)member count head arity typed).
Qed.
Theorem declared_body:forall m j d ty,m<k->nth_error(data m)j=Some d->
  getAppFn(NestedRootData.result d)=EFVar(ctxNumParams ctx+m)ty->
  length(getAppArgs(NestedRootData.result d))=length(ids m)->
  forall names us ds hs cty pds body,length names=length hs->
  FormerReplacementReading.FormerApplications cval env phi names us ds hs(hiAt ctx 0)(frame carrier)->
  (forall h,In h(ds++hs)->bvarBound h=0)->fvarRange cty=0->bvarBound cty=0->
  InductiveBlocks.stripPis(length ds)cty=Some(pds,body)->nestCrest names us ds hs cty=Some(NestedRootData.crest d)->
  constructor m j∈interp cval env phi
    (HoleMonotonicity.consList(map(fun a=>interp cval env phi(frame carrier)(readAt(hiAt ctx 0)a))ds)(frame carrier))body.
Proof.
  intros m j d ty member found head arity names us ds hs cty pds body count applications closed_images free bound strip crest_run.
  rewrite <-(DeclaredConstructorReading.nestCrest_declared_read cval env phi names us ds hs cty(NestedRootData.crest d)pds body
    (hiAt ctx 0)(frame carrier)count applications closed_images free bound strip crest_run).
  exact(crest m j d ty member found head arity).
Qed.
End Model.
End NestedConstructorTyping.
Print Assumptions NestedConstructorTyping.declared_body.
