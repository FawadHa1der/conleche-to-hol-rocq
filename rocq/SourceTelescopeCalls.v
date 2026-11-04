(** Function-valued recursive fields supply all guarded predecessor calls.
    A call follows a source-normalized Pi path with fitting arguments; the
    leaf's typed membership and its ordinary indices force the call into
    the corresponding restricted LFP fibre. Matching these paths against
    the generated ihParts syntax remains a separate syntactic bridge. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity OpenTyping FlatPosDeriv FlatPosMono HoleMono HoleFrame
  FieldWalkFacts FieldInvariants FieldPrefixTyping FlatTeleAcc CtorReturn FlatBlockAccess
  IndexedCtor ConstructorDecoding RecursiveLeaf FlatFieldTelescope UnionRec SourceFieldPrefix SourceFieldInvariants SourceFieldPath SourceFrame SourceClaims SourceFramedReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTelescopeCalls.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivity FlatPositivityMono ConstructorFieldWalk.
Definition LeafPath ctx(ids:nat->list Expr)dep nf ds leaf t:=
  FlatFieldTelescope.Path ctx dep nf ds leaf /\ Scoped(dep+length ds)leaf /\
  (exists ty,getAppFn leaf=EFVar(ctxNumParams ctx+t)ty) /\
  forallb(fun a=>negb(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx 0)a))(getAppArgs leaf)=true /\
  length(getAppArgs leaf)=length(ids t).
Section Calls.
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
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Local Abbreviation restricted:=(ConstructorDecoding.restricted C M H cval env phi w k u indices frame fields results).
Definition indexAt x l(ds:list Expr)leaf t xs ys:=IndexedConstructors.indexValue C M H cval env phi(u t)
  (HoleMonotonicity.consList(firstn l xs++ys)(frame x))(map(readAt(hiAt ctx 0+l+length ds))(getAppArgs leaf)).
Definition Calls(e:nat*(nat*list V))z:=exists d l nf kind t ds leaf v ys,
  nth_error(data(fst e))(fst(snd e))=Some d /\
  nth_error(FlatBlockAccessibility.datumKinds d)l=Some kind /\ FlatFieldTelescope.Targets kind t /\
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf /\
  LeafPath ctx ids(hiAt ctx 0+l)nf ds leaf t /\ nth_error(snd(snd e))l=Some v /\
  HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(firstn l(snd(snd e)))(frame carrier))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0+l)ds)ys /\
  z=UnionRecursion.tagged C M t(indexAt carrier l ds leaf t(snd(snd e))ys)(SpineModel.apps v ys).
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf.
Lemma normal_frame:forall dep e nf,SourceFrame.Frame dep e->opWhnf ops env dep e=ret nf->SourceFrame.Frame dep nf.
Proof. intros dep e nf hf hr;exact(proj1(normal dep e nf hr hf)). Qed.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis annotated:forall m,m<k->forall d,In d(data m)->SourceFramedReading.On env model phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Lemma prefix_length:forall(xs:list V)l v,nth_error xs l=Some v->length(firstn l xs)=l.
Proof. intros xs l v hv;rewrite length_firstn;apply Nat.min_l;assert(l<length xs)by(apply nth_error_Some;rewrite hv;discriminate);lia. Qed.
Theorem checked_leaf_path:forall m d l kind t nf,m<k->In d(data m)->
  nth_error(FlatBlockAccessibility.datumKinds d)l=Some kind->FlatFieldTelescope.Targets kind t->
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->
  t<k /\ exists ds leaf,LeafPath ctx ids(hiAt ctx 0+l)nf ds leaf t.
Proof.
  intros m d l kind t nf hm hd hk ht hn;destruct(checked m hm d hd)as[hdr _].
  destruct(ConstructorFieldPrefixTyping.normal_indexed ops env ctx [] _ _ _ _ _ _ _ hdr l nf hn)as[a[kind'[ha[hk' hflat]]]].
  rewrite hk in hk';inversion hk';subst kind'.
  pose proof(SourceFieldInvariants.frames_nth _ _ l a
    (proj1(SourceFieldInvariants.fields_frames ops env normal_frame ctx[]_ _ _ _ _ _ _ hdr(proj1(annotated m hm d hd))))ha)as hsa.
  destruct(SourceFieldPath.checked ops env ctx normal_frame _ _ _ _ _ hflat hsa t ids ht former_arity)
    as[htk[ds[leaf[ty[hp[hsl[hh[hg har]]]]]]]].
  split;[exact htk|exists ds,leaf;split;[exact hp|split;[exact hsl|split;[exists ty;exact hh|auto]]]].
Qed.
Theorem field_target:forall m d x xs l kind t nf ds leaf v ys,m<k->In d(data m)->
  Tuples.InTupleSpace C M w k indices x->
  HoleMonotonicity.SpineFit cval env phi(frame x)(FlatBlockAccessibility.normalFields ctx d)xs->
  nth_error(FlatBlockAccessibility.datumKinds d)l=Some kind->FlatFieldTelescope.Targets kind t->
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->
  LeafPath ctx ids(hiAt ctx 0+l)nf ds leaf t->nth_error xs l=Some v->
  HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(firstn l xs)(frame x))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0+l)ds)ys->
  t<k /\ indexAt x l ds leaf t xs ys ∈ indices t /\
    SpineModel.apps v ys ∈ P.app C M(x t)(indexAt x l ds leaf t xs ys).
Proof.
  intros m d x xs l kind t nf ds leaf v ys hm hd hx hf hk hkind hn[hp[hsl[[ty hh][hg har]]]]hv hys.
  pose proof(proj1(checked_leaf_path m d l kind t nf hm hd hk hkind hn))as ht.
  destruct(checked m hm d hd)as[hdr _].
  assert(hcrest:SourceFramedReading.At env model phi(frame x)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
  { exact(proj1(proj2(annotated m hm d hd)(frame x)(frame x)(MemberHoleFrames.accRel_refl C M H cval env phi w k u ids params x hx))). }
  destruct(SourceFieldPrefix.typed C M H env model phi ops normal ctx [] _ _ _ _ _ _ _ hdr(frame x)hcrest xs hf l nf v hn hv)as[hty hmem].
  destruct(FlatFieldTelescope.apply_path C M H cval env phi ctx _ _ _ _ hp _ v hty hmem ys hys)as[hleaf hval].
  rewrite FlatFieldTelescope.consList_append in hleaf,hval.
  assert(hlen:length(firstn l xs++ys)=l+length ds).
  { rewrite length_app,prefix_length with(v:=v)by exact hv.
    pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hys)as hylen.
    rewrite ConstructorFieldInvariants.readFields_length in hylen;lia. }
  split;[exact ht|].
  unfold indexAt;unfold hiAt in hleaf,hval|-*;rewrite Nat.add_0_r in hleaf,hval|-*.
  replace(ctxNumParams ctx+k+l+length ds)with(ctxNumParams ctx+k+(l+length ds))in hleaf,hval|-*by lia.
  exact(RecursiveFieldLeaf.member_target C M H cval env phi w(ctxNumParams ctx)k(l+length ds)u ids params x t leaf ty(firstn l xs++ys)(SpineModel.apps v ys)
    hx ht hlen hh har hleaf hval).
Qed.
Theorem index_independent:forall l ds leaf t nf xs ys v,
  LeafPath ctx ids(hiAt ctx 0+l)nf ds leaf t->nth_error xs l=Some v->length ys=length ds->
  forall x y,indexAt x l ds leaf t xs ys=indexAt y l ds leaf t xs ys.
Proof.
  intros l ds leaf t nf xs ys v[hp[hs[hh[hg har]]]]hv hlen x y.
  unfold indexAt,IndexedConstructors.indexValue;f_equal;rewrite !map_map;apply map_ext_in;intros a ha.
  replace(hiAt ctx 0+l+length ds)with(hiAt ctx 0+(l+length ds))in hs|-*by lia.
  apply(ConstructorReturnReading.return_guard_agree C M H cval env phi ctx(l+length ds)leaf hs hg u ids params x y(firstn l xs++ys)).
  - rewrite length_app,prefix_length with(v:=v)by exact hv;lia.
  - exact ha.
Qed.
Theorem calls_from_fit:forall pred:V->Prop,forall m i j xs,m<k->i ∈ indices m->
  ConstructorDecoding.Fit C M H cval env phi u frame fields results(restricted pred)m i j xs->
  forall z,Calls(m,(j,xs))z->pred z.
Proof.
  intros pred m i j xs hm hi[hj[hfit hidx]]z[d[l[nf[kind[t[ds[leaf[v[ys[hd[hk[hkind[hn[hp[hv[hys ->]]]]]]]]]]]]]]]].
  cbn[fst snd]in hd,hv,hys|-*.
  assert(hdin:In d(data m))by(eapply nth_error_In;exact hd).
  assert(hfields:nth_error(fields m)j=Some(FlatBlockAccessibility.normalFields ctx d)).
  { unfold FlatBlockAccessibility.fields;rewrite nth_error_map,hd;reflexivity. }
  rewrite(nth_error_nth _ _ [] hfields)in hfit.
  assert(hys':HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(firstn l xs)(frame(restricted pred)))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0+l)ds)ys).
  { eapply FlatFieldTelescope.fit_congr;[exact(proj1 hp)|lia| |exact hys].
    replace(hiAt ctx 0+l)with(hiAt ctx 0+length(firstn l xs))by(rewrite prefix_length with(v:=v)by exact hv;reflexivity).
    apply FlatFieldTelescope.frames_agree. }
  destruct(field_target m d(restricted pred)xs l kind t nf ds leaf v ys hm hdin(Tuples.sepTuple_mem C M H w k indices _ _)hfit hk hkind hn hp hv hys')as[ht[htidx htmem]].
  pose proof(ConstructorDecoding.restricted_member C M H cval env phi w k u indices frame fields results pred t(indexAt(restricted pred)l ds leaf t xs ys)(SpineModel.apps v ys)ht htidx htmem)as[_ hpred].
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hys)as hylen.
  rewrite ConstructorFieldInvariants.readFields_length in hylen.
  rewrite <-(index_independent l ds leaf t nf xs ys v hp hv hylen(restricted pred)carrier);exact hpred.
Qed.
End Calls.
End SourceTelescopeCalls.
Print Assumptions SourceTelescopeCalls.calls_from_fit.
