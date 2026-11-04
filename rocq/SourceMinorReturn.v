(** Assemble each actual source-generated minor type as the graph step's
    minor type. IH rows, their scopes, prior-motive lookup, and the typed
    result-index projection are derived here. Atomic named assignments,
    field-domain agreement and original/retained index reading are the
    previously proved installation bridges, kept explicit in this API. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenSyntaxFacts OpenTyping FlatPosMono
  HoleMono HoleFrame FlatTeleAcc U4Slots FieldWalkFacts FieldInvariants CtorReturn FlatBlockAccess IndexedCtor
  FlatFieldTelescope ConstructorReturnTyping RecursiveMinor FlatRecursor TupleTower
  FreeReplacementReading RestoredTelescopeSyntax RestoredTelescopeReading RestoredFieldPaths
  GeneratedSlotList GeneratedMinorReading GeneratedMinorSlotReading GeneratedMinorScopes ClassMotiveOrder
  GeneratedRecursorTypeReading GeneratedMinorTypeReading GeneratedMinorConclusion GeneratedMajorReading
  NormalTelescopeDomains OpenTelescopeReading ClassFieldBounds.
From ConLeche Require Import SourceClaims SourceFrame SourceFramedReading SourceTelescopeReading SourceFieldInvariants.
Import ListNotations.
Unset Implicit Arguments.
Module SourceMinorReturn.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenSyntaxFacts OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredFieldPaths.
Section Models.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame
  (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Lemma normal_frame:forall d e nf,SourceFrame.Frame d e->opWhnf ops env d e=ret nf->SourceFrame.Frame d nf.
Proof. intros d e nf hf hr;exact(proj1(normal d e nf hr hf)). Qed.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis annotated:forall m,m<k->forall d,In d(data m)->SourceFramedReading.On env model phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Lemma result_fits:forall m j d ty,m<k->nth_error(data m)j=Some d->
  getAppFn(FlatBlockAccessibility.datumResult d)=EFVar(ctxNumParams ctx+m)ty->
  length(getAppArgs(FlatBlockAccessibility.datumResult d))=length(ids m)->forall xs,
  HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  HoleMonotonicity.SpineFit cval env phi params(ids m)(GeneratedMinorConclusion.resultArgs C M H cval env phi ctx w u ids params data m j xs).
Proof.
  intros m j d ty hm hd hh har xs hx;assert(hin:In d(data m))by(eapply nth_error_In;exact hd).
  destruct(checked m hm d hin)as[hdr hguards].
  assert(ht:SourceFramedReading.At env model phi(frame carrier)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
  { apply(proj1(proj2(annotated m hm d hin)(frame carrier)(frame carrier)
      ltac:(apply(MemberHoleFrames.accRel_refl C M H cval env phi w k u ids params);apply(Tuples.lfpTuple_mem C M H)))). }
  pose proof(SourceTelescopeReading.tail C M H env model phi ops normal ctx[]
    _ _ _ _ _ _ _ hdr(frame carrier)ht xs hx)as htail0.
  pose proof(SourceFramedReading.at_type env model phi _ _ _ htail0)as htail.
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hx)as hlen;
    unfold FlatBlockAccessibility.normalFields in hlen;rewrite ConstructorFieldInvariants.readFields_length in hlen.
  destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx[]_ _ _ _ _ _ _ hdr)as[_[_ hn]].
  unfold GeneratedMinorConclusion.resultArgs.
  assert(hres:nth_error(FlatBlockAccessibility.results ctx data m)j=Some(FlatBlockAccessibility.resultIndices ctx d))
    by(unfold FlatBlockAccessibility.results;rewrite nth_error_map,hd;reflexivity).
  rewrite(nth_error_nth _ _ []hres).
  change(HoleMonotonicity.SpineFit cval env phi params(ids m)
    (map(interp cval env phi(HoleMonotonicity.consList xs(frame carrier)))
      (map(readAt(hiAt ctx 0+FlatBlockAccessibility.datumN d))(getAppArgs(FlatBlockAccessibility.datumResult d))))).
  assert(hdep:hiAt ctx 0=ctxNumParams ctx+k)by(unfold hiAt;lia);rewrite hdep in htail|-*.
  exact(ConstructorReturnTyping.member_return_fit C M H cval env phi w(ctxNumParams ctx)k(FlatBlockAccessibility.datumN d)u ids params carrier m
    (FlatBlockAccessibility.datumResult d)ty xs(Tuples.lfpTuple_mem C M H _ _ _ _)hm ltac:(lia)hh har htail).
Qed.
End Models.
End SourceMinorReturn.
Print Assumptions SourceMinorReturn.result_fits.
