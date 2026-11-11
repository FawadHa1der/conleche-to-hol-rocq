(** Constructor values for the accepted accessible carrier inhabit the
    actual checked constructor crest. Result typing is stated as an index
    spine fit and the checked member head, not as a value-model premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleAcc HoleFrame IndexedCtor
  FieldWalkFacts FieldInvariants CtorReturn FlatTeleAcc FlatBlockAccess FlatBlockValues InductiveValues ConstructorTypeReading ConstructorReturnTyping
  FormerReplacementReading DeclaredCrestReading SourceClaims SourceFramedReading SourceInductiveValues SourceTelescopeReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructorTyping.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Derived.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Local Abbreviation fields:=(FlatBlockAccessibility.fields ctx data).
Local Abbreviation results:=(FlatBlockAccessibility.results ctx data).
Local Abbreviation carrier:=(AcceptedInductiveValues.carrier C M H cval env phi ctx w u ids params data).
Local Abbreviation constructor:=(AcceptedInductiveValues.constructor C M H cval env phi ctx w u ids params data).
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis annotated:forall m,m<k->forall d,In d(data m)->SourceFramedReading.On env model phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis sized:forall m,m<k ->forall d,In d(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi w rel(FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name ->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Lemma constructor_mem_crest_fit:forall m j d ty,m<k->nth_error(data m)j=Some d ->
  getAppFn(FlatBlockAccessibility.datumResult d)=EFVar(ctxNumParams ctx+m)ty ->
  (forall xs,HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs ->
    HoleMonotonicity.SpineFit cval env phi params(ids m)
      (map(interp cval env phi(HoleMonotonicity.consList xs(frame carrier)))(FlatBlockAccessibility.resultIndices ctx d))) ->
  constructor m j ∈ interp cval env phi(frame carrier)(readAt(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
Proof.
  intros m j d ty hm hd hh hfit;assert(hdin:In d(data m))by(eapply nth_error_In;exact hd).
  assert(hfs:nth j(fields m)[]=FlatBlockAccessibility.normalFields ctx d).
  { apply nth_error_nth;unfold FlatBlockAccessibility.fields;rewrite nth_error_map,hd;reflexivity. }
  assert(hres:nth j(results m)[]=FlatBlockAccessibility.resultIndices ctx d).
  { apply nth_error_nth;unfold FlatBlockAccessibility.results;rewrite nth_error_map,hd;reflexivity. }
  assert(hj:j<length(fields m)).
  { unfold FlatBlockAccessibility.fields;rewrite length_map;apply nth_error_Some;rewrite hd;discriminate. }
  pose proof(SourceInductiveValues.constructor_mem C M H env model phi ops ctx w u ids params data normal checked annotated sized former_arity OccChoice TupleExt TreeMeta m j hm hj)as hv.
  assert(hidx:forall xs,HoleMonotonicity.SpineFit cval env phi(frame carrier)(nth j(fields m)[])xs ->
    IndexedConstructors.indexValue C M H cval env phi(u m)(HoleMonotonicity.consList xs(frame carrier))(nth j(results m)[]) ∈ indices m).
  { intros xs hx;rewrite hfs in hx;rewrite hres;apply(MemberHoleFrames.indices_fit C M H cval env phi u ids params);apply hfit;exact hx. }
  specialize(hv hidx);change(constructor m j ∈ InductiveValues.piFields C M H cval env phi(frame carrier)(nth j(fields m)[])
    (fun rho=>P.app C M(carrier m)(IndexedConstructors.indexValue C M H cval env phi(u m)rho(nth j(results m)[]))))in hv.
  rewrite hfs,hres in hv;destruct(checked m hm d hdin)as[hdfields hguards].
  assert(ht:SourceFramedReading.At env model phi(frame carrier)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
  { apply(proj1(proj2(annotated m hm d hdin)(frame carrier)(frame carrier)ltac:(apply(MemberHoleFrames.accRel_refl C M H cval env phi w k u ids params);apply(Tuples.lfpTuple_mem C M H)))). }
  pose proof(SourceTelescopeReading.constructor_type C M H env model phi ops normal ctx []
    (ctxNumParams ctx)k(FlatBlockAccessibility.datumN d)(FlatBlockAccessibility.datumCrest d)(FlatBlockAccessibility.datumKinds d)(FlatBlockAccessibility.datumInputs d)(FlatBlockAccessibility.datumNormals d)(FlatBlockAccessibility.datumResult d))as he.
  assert(hdep:hiAt ctx 0=ctxNumParams ctx+k)by(unfold hiAt;lia).
  rewrite hdep in hdfields,ht;specialize(he hdfields u ids params carrier m ty hm hh ht).
  unfold FlatBlockAccessibility.normalFields,FlatBlockAccessibility.resultIndices in hfit;rewrite hdep in hfit.
  specialize(he hfit).
  change(interp cval env phi(frame carrier)(readAt(ctxNumParams ctx+k)(FlatBlockAccessibility.datumCrest d))=
    InductiveValues.piFields C M H cval env phi(frame carrier)(FlatTelescopeAccessibility.readFields(ctxNumParams ctx+k)(FlatBlockAccessibility.datumNormals d))
    (fun rho=>P.app C M(carrier m)(IndexedConstructors.indexValue C M H cval env phi(u m)rho(map(readAt(ctxNumParams ctx+k+FlatBlockAccessibility.datumN d))(getAppArgs(FlatBlockAccessibility.datumResult d))))))in he.
  unfold FlatBlockAccessibility.normalFields,FlatBlockAccessibility.resultIndices in hv;rewrite hdep in hv|-*;rewrite he;exact hv.
Qed.
Theorem constructor_mem_crest:forall m j d ty,m<k->nth_error(data m)j=Some d ->
  getAppFn(FlatBlockAccessibility.datumResult d)=EFVar(ctxNumParams ctx+m)ty ->
  length(getAppArgs(FlatBlockAccessibility.datumResult d))=length(ids m) ->
  constructor m j ∈ interp cval env phi(frame carrier)(readAt(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
Proof.
  intros m j d ty hm hd hh har;apply(constructor_mem_crest_fit m j d ty hm hd hh);intros xs hfit.
  assert(hdin:In d(data m))by(eapply nth_error_In;exact hd).
  destruct(checked m hm d hdin)as[hdr hguards].
  assert(ht:SourceFramedReading.At env model phi(frame carrier)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
  { apply(proj1(proj2(annotated m hm d hdin)(frame carrier)(frame carrier)
      ltac:(apply(MemberHoleFrames.accRel_refl C M H cval env phi w k u ids params);apply(Tuples.lfpTuple_mem C M H)))). }
  pose proof(SourceTelescopeReading.tail C M H env model phi ops normal ctx []
    (FlatBlockAccessibility.datumN d)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)(FlatBlockAccessibility.datumKinds d)(FlatBlockAccessibility.datumInputs d)(FlatBlockAccessibility.datumNormals d)(FlatBlockAccessibility.datumResult d)
    hdr(frame carrier)ht xs hfit)as htail0.
  pose proof(SourceFramedReading.at_type env model phi _ _ _ htail0)as htail.
  assert(hlen:length xs=FlatBlockAccessibility.datumN d).
  { pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi(FlatBlockAccessibility.normalFields ctx d)(frame carrier)xs hfit)as hl.
    unfold FlatBlockAccessibility.normalFields in hl;rewrite ConstructorFieldInvariants.readFields_length in hl.
    destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx [](FlatBlockAccessibility.datumN d)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)
      (FlatBlockAccessibility.datumKinds d)(FlatBlockAccessibility.datumInputs d)(FlatBlockAccessibility.datumNormals d)(FlatBlockAccessibility.datumResult d)hdr)as[hk[ha hn]];lia. }
  assert(hdep:hiAt ctx 0=ctxNumParams ctx+k)by(unfold hiAt;lia).
  unfold FlatBlockAccessibility.resultIndices;rewrite hdep;rewrite hdep in htail.
  exact(ConstructorReturnTyping.member_return_fit C M H cval env phi w(ctxNumParams ctx)k(FlatBlockAccessibility.datumN d)u ids params carrier m(FlatBlockAccessibility.datumResult d)ty xs
    (Tuples.lfpTuple_mem C M H _ _ _ _)hm hlen hh har htail).
Qed.
Theorem constructor_mem_declared_body:forall m j d ty,m<k->nth_error(data m)j=Some d ->
  getAppFn(FlatBlockAccessibility.datumResult d)=EFVar(ctxNumParams ctx+m)ty ->
  length(getAppArgs(FlatBlockAccessibility.datumResult d))=length(ids m) ->
  forall names us ds holes cty pds body,
  length names=length holes ->
  FormerReplacementReading.FormerApplications cval env phi names us ds holes(hiAt ctx 0)(frame carrier) ->
  (forall h,In h(ds++holes)->bvarBound h=0)->fvarRange cty=0->bvarBound cty=0 ->
  InductiveBlocks.stripPis(length ds)cty=Some(pds,body) ->
  nestCrest names us ds holes cty=Some(FlatBlockAccessibility.datumCrest d) ->
  constructor m j ∈ interp cval env phi
    (HoleMonotonicity.consList(map(fun a=>interp cval env phi(frame carrier)(readAt(hiAt ctx 0)a))ds)(frame carrier))body.
Proof.
  intros m j d ty hm hd hh hf names us ds holes cty pds body hl ha hc hff hbb hs hr.
  rewrite <-(DeclaredConstructorReading.nestCrest_declared_read cval env phi names us ds holes cty(FlatBlockAccessibility.datumCrest d)pds body(hiAt ctx 0)(frame carrier)hl ha hc hff hbb hs hr).
  exact(constructor_mem_crest m j d ty hm hd hh hf).
Qed.
End Derived.
End SourceConstructorTyping.
Print Assumptions SourceConstructorTyping.constructor_mem_crest.
Print Assumptions SourceConstructorTyping.constructor_mem_declared_body.
