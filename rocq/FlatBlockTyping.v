(** Constructor values for the accepted accessible carrier inhabit the
    actual checked constructor crest. Result typing is stated as an index
    spine fit and the checked member head, not as a value-model premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleAcc HoleFrame IndexedCtor
  FieldWalkFacts FieldInvariants CtorReturn FlatTeleAcc FlatBlockAccess FlatBlockValues InductiveValues ConstructorTypeReading ConstructorReturnTyping
  FormerReplacementReading DeclaredCrestReading.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedConstructorTyping.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Module FB:=FlatBlockAccessibility.
Module AV:=AcceptedInductiveValues.
Module HF:=MemberHoleFrames.
Module IC:=IndexedConstructors.
Module HM:=HoleMonotonicity.
Module HA:=HoleAccessibility.
Module FT:=FlatTelescopeAccessibility.
Module T:=Tuples.
Module A:=Accessibility.
Module CT:=ConstructorTypeReading.
Module FR:=FormerReplacementReading.
Module DR:=DeclaredConstructorReading.
Module RT:=ConstructorReturnTyping.
Section Derived.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FB.CtorDatum).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(HF.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(HF.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(HF.accRel C M H cval env phi w k u ids params).
Local Abbreviation fields:=(FB.fields ctx data).
Local Abbreviation results:=(FB.results ctx data).
Local Abbreviation carrier:=(AV.carrier C M H cval env phi ctx w u ids params data).
Local Abbreviation constructor:=(AV.constructor C M H cval env phi ctx w u ids params data).
Hypothesis whnf_reading:WhnfTypeReading cval env phi ops.
Hypothesis checked:forall m,m<k ->forall d,In d(data m)->FB.DatumChecked ops env ctx d.
Hypothesis scoped:forall m,m<k ->forall d,In d(data m)->Scoped(hiAt ctx 0)(FB.datumCrest d).
Hypothesis graded:forall m,m<k ->forall d,In d(data m)->GradedOn cval env phi rel(hiAt ctx 0)(FB.datumCrest d).
Hypothesis sized:forall m,m<k ->forall d,In d(data m)->FT.FieldsBoundOn C M H cval env phi w rel(FT.readFields(hiAt ctx 0)(FB.datumInputs d)).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name ->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Context(OccChoice:P.Meta(V->@HA.Occ V))(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(A.BT V)).
Lemma constructor_mem_crest_fit:forall m j d ty,m<k->nth_error(data m)j=Some d ->
  getAppFn(FB.datumResult d)=EFVar(ctxNumParams ctx+m)ty ->
  (forall xs,HM.SpineFit cval env phi(frame carrier)(FB.normalFields ctx d)xs ->
    HM.SpineFit cval env phi params(ids m)
      (map(interp cval env phi(HM.consList xs(frame carrier)))(FB.resultIndices ctx d))) ->
  constructor m j ∈ interp cval env phi(frame carrier)(readAt(hiAt ctx 0)(FB.datumCrest d)).
Proof.
  intros m j d ty hm hd hh hfit;assert(hdin:In d(data m))by(eapply nth_error_In;exact hd).
  assert(hfs:nth j(fields m)[]=FB.normalFields ctx d).
  { apply nth_error_nth;unfold FB.fields;rewrite nth_error_map,hd;reflexivity. }
  assert(hres:nth j(results m)[]=FB.resultIndices ctx d).
  { apply nth_error_nth;unfold FB.results;rewrite nth_error_map,hd;reflexivity. }
  assert(hj:j<length(fields m)).
  { unfold FB.fields;rewrite length_map;apply nth_error_Some;rewrite hd;discriminate. }
  pose proof(AV.constructor_mem C M H cval env phi ops ctx w u ids params data whnf_reading checked scoped graded sized former_arity OccChoice TupleExt TreeMeta m j hm hj)as hv.
  assert(hidx:forall xs,HM.SpineFit cval env phi(frame carrier)(nth j(fields m)[])xs ->
    IC.indexValue C M H cval env phi(u m)(HM.consList xs(frame carrier))(nth j(results m)[]) ∈ indices m).
  { intros xs hx;rewrite hfs in hx;rewrite hres;apply(HF.indices_fit C M H cval env phi u ids params);apply hfit;exact hx. }
  specialize(hv hidx);change(constructor m j ∈ InductiveValues.piFields C M H cval env phi(frame carrier)(nth j(fields m)[])
    (fun rho=>P.app C M(carrier m)(IC.indexValue C M H cval env phi(u m)rho(nth j(results m)[]))))in hv.
  rewrite hfs,hres in hv;destruct(checked m hm d hdin)as[hdfields hguards].
  assert(ht:TypeAt cval env phi(frame carrier)(hiAt ctx 0)(FB.datumCrest d)).
  { apply(proj1(graded m hm d hdin(frame carrier)(frame carrier)ltac:(apply(HF.accRel_refl C M H cval env phi w k u ids params);apply(T.lfpTuple_mem C M H)))). }
  pose proof(CT.fieldsD_constructor_type C M H cval env phi ops ctx [] whnf_reading
    (ctxNumParams ctx)k(FB.datumN d)(FB.datumCrest d)(FB.datumKinds d)(FB.datumInputs d)(FB.datumNormals d)(FB.datumResult d))as he.
  assert(hdep:hiAt ctx 0=ctxNumParams ctx+k)by(unfold hiAt;lia).
  rewrite hdep in hdfields,ht;specialize(he hdfields ltac:(rewrite <-hdep;exact(scoped m hm d hdin))u ids params carrier m ty hm hh ht).
  unfold FB.normalFields,FB.resultIndices in hfit;rewrite hdep in hfit.
  specialize(he hfit).
  change(interp cval env phi(frame carrier)(readAt(ctxNumParams ctx+k)(FB.datumCrest d))=
    InductiveValues.piFields C M H cval env phi(frame carrier)(FT.readFields(ctxNumParams ctx+k)(FB.datumNormals d))
    (fun rho=>P.app C M(carrier m)(IC.indexValue C M H cval env phi(u m)rho(map(readAt(ctxNumParams ctx+k+FB.datumN d))(getAppArgs(FB.datumResult d))))))in he.
  unfold FB.normalFields,FB.resultIndices in hv;rewrite hdep in hv|-*;rewrite he;exact hv.
Qed.
Theorem constructor_mem_crest:forall m j d ty,m<k->nth_error(data m)j=Some d ->
  getAppFn(FB.datumResult d)=EFVar(ctxNumParams ctx+m)ty ->
  length(getAppArgs(FB.datumResult d))=length(ids m) ->
  constructor m j ∈ interp cval env phi(frame carrier)(readAt(hiAt ctx 0)(FB.datumCrest d)).
Proof.
  intros m j d ty hm hd hh har;apply(constructor_mem_crest_fit m j d ty hm hd hh);intros xs hfit.
  assert(hdin:In d(data m))by(eapply nth_error_In;exact hd).
  destruct(checked m hm d hdin)as[hdr hguards].
  assert(ht:TypeAt cval env phi(frame carrier)(hiAt ctx 0)(FB.datumCrest d)).
  { apply(proj1(graded m hm d hdin(frame carrier)(frame carrier)
      ltac:(apply(HF.accRel_refl C M H cval env phi w k u ids params);apply(T.lfpTuple_mem C M H)))). }
  pose proof(RT.fieldsD_tail_type C M H cval env phi ops ctx [] whnf_reading
    (FB.datumN d)(hiAt ctx 0)(FB.datumCrest d)(FB.datumKinds d)(FB.datumInputs d)(FB.datumNormals d)(FB.datumResult d)
    hdr(scoped m hm d hdin)(frame carrier)ht xs hfit)as htail.
  assert(hlen:length xs=FB.datumN d).
  { pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi(FB.normalFields ctx d)(frame carrier)xs hfit)as hl.
    unfold FB.normalFields in hl;rewrite ConstructorFieldInvariants.readFields_length in hl.
    destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx [](FB.datumN d)(hiAt ctx 0)(FB.datumCrest d)
      (FB.datumKinds d)(FB.datumInputs d)(FB.datumNormals d)(FB.datumResult d)hdr)as[hk[ha hn]];lia. }
  assert(hdep:hiAt ctx 0=ctxNumParams ctx+k)by(unfold hiAt;lia).
  unfold FB.resultIndices;rewrite hdep;rewrite hdep in htail.
  exact(RT.member_return_fit C M H cval env phi w(ctxNumParams ctx)k(FB.datumN d)u ids params carrier m(FB.datumResult d)ty xs
    (T.lfpTuple_mem C M H _ _ _ _)hm hlen hh har htail).
Qed.
Theorem constructor_mem_declared_body:forall m j d ty,m<k->nth_error(data m)j=Some d ->
  getAppFn(FB.datumResult d)=EFVar(ctxNumParams ctx+m)ty ->
  length(getAppArgs(FB.datumResult d))=length(ids m) ->
  forall names us ds holes cty pds body,
  length names=length holes ->
  FR.FormerApplications cval env phi names us ds holes(hiAt ctx 0)(frame carrier) ->
  (forall h,In h(ds++holes)->bvarBound h=0)->fvarRange cty=0->bvarBound cty=0 ->
  InductiveBlocks.stripPis(length ds)cty=Some(pds,body) ->
  nestCrest names us ds holes cty=Some(FB.datumCrest d) ->
  constructor m j ∈ interp cval env phi
    (HM.consList(map(fun a=>interp cval env phi(frame carrier)(readAt(hiAt ctx 0)a))ds)(frame carrier))body.
Proof.
  intros m j d ty hm hd hh hf names us ds holes cty pds body hl ha hc hff hbb hs hr.
  rewrite <-(DR.nestCrest_declared_read cval env phi names us ds holes cty(FB.datumCrest d)pds body(hiAt ctx 0)(frame carrier)hl ha hc hff hbb hs hr).
  exact(constructor_mem_crest m j d ty hm hd hh hf).
Qed.
End Derived.
End AcceptedConstructorTyping.
Print Assumptions AcceptedConstructorTyping.constructor_mem_crest.
Print Assumptions AcceptedConstructorTyping.constructor_mem_declared_body.
