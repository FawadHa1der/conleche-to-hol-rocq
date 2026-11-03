(** The original retained index arguments of a recursive field fit the
    member index telescope. This preserves the arguments themselves, not
    only their squashed tuple, and therefore supports exact generated IH
    types even when the index universe is Prop. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FlatBlockAccess
  FieldInvariants FieldPrefixTyping CtorReturn ConstructorReturnTyping IndexedCtor
  FlatFieldTelescope TelescopeRecursiveCalls TupleTower TupleProjection.
Import ListNotations.
Unset Implicit Arguments.
Module RecursiveIndexFit.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Fit.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Definition args x l(ds:list Expr)leaf xs ys:=map(fun a=>interp cval env phi
  (HoleMonotonicity.consList ys(HoleMonotonicity.consList(firstn l xs)(frame x)))
  (readAt(hiAt ctx 0+l+length ds)a))(getAppArgs leaf).
Lemma indexAt_args:forall x l ds leaf t xs ys,
  TelescopeRecursiveCalls.indexAt C M H cval env phi ctx u ids params x l ds leaf t xs ys=
  TupleTowers.tupW C M(u t)(args x l ds leaf xs ys).
Proof. intros;unfold TelescopeRecursiveCalls.indexAt,IndexedConstructors.indexValue,args;
  rewrite FlatFieldTelescope.consList_append,map_map;reflexivity. Qed.
Hypothesis whnf_reading:WhnfTypeReading cval env phi ops.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis graded:forall m,m<k->forall d,In d(data m)->GradedOn cval env phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis former_arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Theorem field_indices_fit:forall m d x xs l kind t nf ds leaf v ys,m<k->In d(data m)->
  Tuples.InTupleSpace C M w k indices x->
  HoleMonotonicity.SpineFit cval env phi(frame x)(FlatBlockAccessibility.normalFields ctx d)xs->
  nth_error(FlatBlockAccessibility.datumKinds d)l=Some kind->FlatFieldTelescope.Targets kind t->
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->
  TelescopeRecursiveCalls.LeafPath ctx ids(hiAt ctx 0+l)nf ds leaf t->nth_error xs l=Some v->
  HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(firstn l xs)(frame x))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0+l)ds)ys->
  HoleMonotonicity.SpineFit cval env phi params(ids t)(args x l ds leaf xs ys).
Proof.
  intros m d x xs l kind t nf ds leaf v ys hm hd hx hf hk hkind hn hp hv hys.
  pose proof(proj1(TelescopeRecursiveCalls.checked_leaf_path C M H cval env phi ops ctx ids data
    whnf_reading checked scoped former_arity m d l kind t nf hm hd hk hkind hn))as ht.
  destruct hp as[hp[hsl[[ty hh][hg har]]]].
  destruct(checked m hm d hd)as[hdr _].
  assert(hcrest:TypeAt cval env phi(frame x)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)).
  { exact(proj1(graded m hm d hd(frame x)(frame x)(MemberHoleFrames.accRel_refl C M H cval env phi w k u ids params x hx))). }
  destruct(ConstructorFieldPrefixTyping.field_typed C M H cval env phi ops ctx [] whnf_reading _ _ _ _ _ _ _ hdr
    (scoped m hm d hd)(frame x)hcrest xs hf l nf v hn hv)as[hty hmem].
  destruct(FlatFieldTelescope.apply_path C M H cval env phi ctx _ _ _ _ hp _ v hty hmem ys hys)as[hleaf hval].
  rewrite FlatFieldTelescope.consList_append in hleaf.
  assert(hlen:length(firstn l xs++ys)=l+length ds).
  { rewrite length_app,TelescopeRecursiveCalls.prefix_length with(v:=v)by exact hv.
    pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hys)as hylen.
    rewrite ConstructorFieldInvariants.readFields_length in hylen;lia. }
  unfold args;rewrite FlatFieldTelescope.consList_append.
  unfold hiAt in hleaf|-*;rewrite Nat.add_0_r in hleaf|-*.
  replace(ctxNumParams ctx+k+l+length ds)with(ctxNumParams ctx+k+(l+length ds))in hleaf|-*by lia.
  rewrite <-map_map.
  exact(ConstructorReturnTyping.member_return_fit C M H cval env phi w(ctxNumParams ctx)k(l+length ds)u ids params x t leaf ty(firstn l xs++ys)
    hx ht hlen hh har hleaf).
Qed.
Theorem field_projection:forall m d x xs l kind t nf ds leaf v ys,m<k->In d(data m)->
  Tuples.InTupleSpace C M w k indices x->
  HoleMonotonicity.SpineFit cval env phi(frame x)(FlatBlockAccessibility.normalFields ctx d)xs->
  nth_error(FlatBlockAccessibility.datumKinds d)l=Some kind->FlatFieldTelescope.Targets kind t->
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->
  TelescopeRecursiveCalls.LeafPath ctx ids(hiAt ctx 0+l)nf ds leaf t->nth_error xs l=Some v->
  HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(firstn l xs)(frame x))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0+l)ds)ys->
  (u t=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi params(ids t)))->
  TupleTowers.projList C M(length(ids t))(TelescopeRecursiveCalls.indexAt C M H cval env phi ctx u ids params x l ds leaf t xs ys)=
  args x l ds leaf xs ys.
Proof.
  intros m d x xs l kind t nf ds leaf v ys hm hd hx hf hk hkind hn hp hv hys hprop.
  rewrite indexAt_args;apply(TupleProjection.projList_tupW C M H(u t)(length(ids t))(TupleTowers.teleOfFields C M H cval env phi params(ids t)));[exact hprop|].
  apply(TupleTowers.fitsS_fields C M H cval env phi);exact(field_indices_fit m d x xs l kind t nf ds leaf v ys hm hd hx hf hk hkind hn hp hv hys).
Qed.
End Fit.
End RecursiveIndexFit.
Print Assumptions RecursiveIndexFit.field_indices_fit.
Print Assumptions RecursiveIndexFit.field_projection.
