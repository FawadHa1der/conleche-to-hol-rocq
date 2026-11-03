(** Guarded calls from direct Recursive slots of the actual retained
    constructor data. Their index readings are independent of the candidate
    tuple, so source field membership discharges the graph induction premise.
    Reflexive function-valued slots are handled separately. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping FlatPosDeriv FlatPosMono FlatPosAcc HoleMono HoleFrame
  FieldWalkFacts FieldInvariants FieldPrefixTyping FlatTeleAcc CtorReturn FlatBlockAccess
  IndexedCtor ConstructorDecoding RecursiveLeaf UnionRec.
Import ListNotations.
Unset Implicit Arguments.
Module DirectRecursiveCalls.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivity FlatPositivityMono ConstructorFieldWalk.
Section Calls.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Local Abbreviation fields:=(FlatBlockAccessibility.fields ctx data).
Local Abbreviation results:=(FlatBlockAccessibility.results ctx data).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Local Abbreviation restricted:=(ConstructorDecoding.restricted C M H cval env phi w k u indices frame fields results).
Definition indexAt x l t nf xs:=IndexedConstructors.indexValue C M H cval env phi(u t)
  (HoleMonotonicity.consList(firstn l xs)(frame x))(map(readAt(hiAt ctx 0+l))(getAppArgs nf)).
Definition Calls(e:nat*(nat*list V))z:=exists d l nf t v,
  nth_error(data(fst e))(fst(snd e))=Some d /\
  nth_error(FlatBlockAccessibility.datumKinds d)l=Some(Recursive t) /\
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf /\
  nth_error(snd(snd e))l=Some v /\
  z=UnionRecursion.tagged C M t(indexAt carrier l t nf(snd(snd e)))v.
Hypothesis whnf_reading:WhnfTypeReading cval env phi ops.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis graded:forall m,m<k->forall d,In d(data m)->GradedOn cval env phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Lemma prefix_length:forall(xs:list V)l v,nth_error xs l=Some v->length(firstn l xs)=l.
Proof. intros xs l v hv;rewrite length_firstn;apply Nat.min_l;assert(l<length xs)by(apply nth_error_Some;rewrite hv;discriminate);lia. Qed.
Theorem field_target:forall m d x xs l t nf v,m<k->In d(data m)->
  Tuples.InTupleSpace C M w k indices x->
  HoleMonotonicity.SpineFit cval env phi(frame x)(FlatBlockAccessibility.normalFields ctx d)xs->
  nth_error(FlatBlockAccessibility.datumKinds d)l=Some(Recursive t)->
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->nth_error xs l=Some v->
  t<k /\ indexAt x l t nf xs ∈ indices t /\ v ∈ P.app C M(x t)(indexAt x l t nf xs).
Proof.
  intros m d x xs l t nf v hm hd hx hf hk hn hv.
  destruct(checked m hm d hd)as[hdr _].
  destruct(ConstructorFieldPrefixTyping.normal_indexed ops env ctx [] _ _ _ _ _ _ _ hdr l nf hn)as[a[kind[ha[hkind hflat]]]].
  rewrite hk in hkind;inversion hkind;subst kind.
  destruct(RecursiveFieldLeaf.recursive_root ops env ctx _ a t nf ids hflat former_arity)as[ht[ty[hh har]]].
  assert(hcrest:TypeAt cval env phi(frame x)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
  { exact(proj1(graded m hm d hd(frame x)(frame x)(MemberHoleFrames.accRel_refl C M H cval env phi w k u ids params x hx))). }
  destruct(ConstructorFieldPrefixTyping.field_typed C M H cval env phi ops ctx [] whnf_reading _ _ _ _ _ _ _ hdr
    (scoped m hm d hd)(frame x)hcrest xs hf l nf v hn hv)as[hty hmem].
  split;[exact ht|].
  unfold indexAt;unfold hiAt in hty,hmem|-*;rewrite Nat.add_0_r in hty,hmem|-*.
  exact(RecursiveFieldLeaf.member_target C M H cval env phi w(ctxNumParams ctx)k l u ids params x t nf ty(firstn l xs)v
    hx ht(prefix_length xs l v hv)hh har hty hmem).
Qed.
Theorem index_independent:forall m d xs l t nf v,m<k->In d(data m)->
  nth_error(FlatBlockAccessibility.datumKinds d)l=Some(Recursive t)->
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->nth_error xs l=Some v->
  forall x y,indexAt x l t nf xs=indexAt y l t nf xs.
Proof.
  intros m d xs l t nf v hm hd hk hn hv x y.
  destruct(checked m hm d hd)as[hdr _].
  destruct(ConstructorFieldPrefixTyping.normal_indexed ops env ctx [] _ _ _ _ _ _ _ hdr l nf hn)as[a[kind[ha[hkind hflat]]]].
  rewrite hk in hkind;inversion hkind;subst kind.
  pose proof(RecursiveFieldLeaf.recursive_guard ops env ctx [] _ 0 a(Recursive t)nf hflat t eq_refl)as hg.
  destruct(ConstructorFieldInvariants.fieldsD_scoped C M H cval env phi ops ctx [] whnf_reading _ _ _ _ _ _ _ hdr(scoped m hm d hd))as[_[hns _]].
  pose proof(ConstructorFieldInvariants.fieldsScoped_nth _ _ l nf hns hn)as hs.
  unfold indexAt,IndexedConstructors.indexValue;f_equal;rewrite !map_map;apply map_ext_in;intros a0 ha0.
  exact(ConstructorReturnReading.return_guard_agree C M H cval env phi ctx l nf hs hg u ids params x y(firstn l xs)
    (prefix_length xs l v hv)a0 ha0).
Qed.
Theorem calls_from_fit:forall pred:V->Prop,forall m i j xs,m<k->i ∈ indices m->
  ConstructorDecoding.Fit C M H cval env phi u frame fields results(restricted pred)m i j xs->
  forall z,Calls(m,(j,xs))z->pred z.
Proof.
  intros pred m i j xs hm hi[hj[hfit hidx]]z[d[l[nf[t[v[hd[hk[hn[hv ->]]]]]]]]].
  cbn[fst snd]in hd,hv|-*.
  assert(hdin:In d(data m))by(eapply nth_error_In;exact hd).
  assert(hfields:nth_error(fields m)j=Some(FlatBlockAccessibility.normalFields ctx d)).
  { unfold FlatBlockAccessibility.fields;rewrite nth_error_map,hd;reflexivity. }
  rewrite(nth_error_nth _ _ [] hfields)in hfit.
  destruct(field_target m d(restricted pred)xs l t nf v hm hdin(Tuples.sepTuple_mem C M H w k indices _ _)hfit hk hn hv)as[ht[htidx htmem]].
  pose proof(ConstructorDecoding.restricted_member C M H cval env phi w k u indices frame fields results pred t(indexAt(restricted pred)l t nf xs)v ht htidx htmem)as[_ hp].
  rewrite <-(index_independent m d xs l t nf v hm hdin hk hn hv(restricted pred)carrier);exact hp.
Qed.
End Calls.
End DirectRecursiveCalls.
Print Assumptions DirectRecursiveCalls.calls_from_fit.
