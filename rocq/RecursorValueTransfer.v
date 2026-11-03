(** Concrete graph-recursion values survive changes that preserve readings
    of their checked field syntax. Decoder, predecessor and step transport
    are derived below. The target and slot conditions concern the accepted
    source field metadata, rather than a caller-provided graph model. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple GraphRec Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FlatBlockAccess
  IndexedCtor InductiveValueTransfer ConstructorDecoding UnionRec FlatFieldTelescope TelescopeRecursiveCalls
  RecursiveHypothesis RecursiveMinor FlatRecursor FlatRecursorValue CurriedIndexRecursor GraphRecTransfer.
Import ListNotations.
Unset Implicit Arguments.
Module RecursorValueTransfer.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Transfer.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(phi phi':Name->nat)(ctx:NestCtx)
  (w:nat)(u u':nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation reads:=(InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi').
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation indices':=(MemberHoleFrames.indices C M H cval' env' phi' u' ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation frame':=(MemberHoleFrames.frame C M H cval' env' phi' k u' ids params).
Local Abbreviation fields:=(FlatBlockAccessibility.fields ctx data).
Local Abbreviation results:=(FlatBlockAccessibility.results ctx data).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Local Abbreviation carrier':=(IndexedConstructors.carrier C M H cval' env' phi' w k u' indices' frame' fields results).
Hypothesis levels:forall m,m<k->u m=u' m.
Hypothesis indices_read:forall m,m<k->reads(ids m).
Hypothesis fields_read:forall m,m<k->forall fs,In fs(fields m)->reads fs.
Hypothesis results_read:forall m,m<k->forall j,reads(nth j(results m)[]).
Hypothesis paths_read:forall m d l nf ds leaf t,m<k->In d(data m)->
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->
  TelescopeRecursiveCalls.LeafPath ctx ids(hiAt ctx 0+l)nf ds leaf t->
  reads(FlatTelescopeAccessibility.readFields(hiAt ctx 0+l)ds) /\
  reads(map(readAt(hiAt ctx 0+l+length ds))(getAppArgs leaf)).
Hypothesis targets:forall m d l kind t nf,m<k->In d(data m)->
  nth_error(FlatBlockAccessibility.datumKinds d)l=Some kind->FlatFieldTelescope.Targets kind t->
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->t<k.
Lemma indices_eq:forall m,m<k->indices m=indices' m.
Proof. exact(InductiveValueTransfer.indices_transfer C M H cval cval' env env' phi phi' k u u' ids params levels indices_read). Qed.
Lemma carrier_eq:forall m,m<k->carrier m=carrier' m.
Proof. exact(InductiveValueTransfer.carrier_transfer C M H cval cval' env env' phi phi' w k u u' ids params fields results levels indices_read fields_read results_read). Qed.
Lemma frame_eq:forall i,frame carrier i=frame' carrier' i.
Proof. apply(InductiveValueTransfer.frame_transfer C M H cval cval' env env' phi phi' k u u' ids params levels indices_read);apply carrier_eq. Qed.
Lemma union_eq:UnionRecursion.unionSet C M k indices carrier=UnionRecursion.unionSet C M k indices' carrier'.
Proof.
  apply(P.ext H);intro z;rewrite !(UnionRecursion.mem_unionSet C M H);split;intros[m[hm[i[hi[x[hx hz]]]]]];
    exists m;split;[exact hm| |exact hm|];exists i;split;[rewrite <-indices_eq by exact hm;exact hi| |rewrite indices_eq by exact hm;exact hi|];
    exists x;split;[rewrite <-carrier_eq by exact hm;exact hx|exact hz|rewrite carrier_eq by exact hm;exact hx|exact hz].
Qed.
Lemma fit_eq:forall m i j xs,m<k->
  (ConstructorDecoding.Fit C M H cval env phi u frame fields results carrier m i j xs<->
   ConstructorDecoding.Fit C M H cval' env' phi' u' frame' fields results carrier' m i j xs).
Proof.
  intros m i j xs hm;unfold ConstructorDecoding.Fit;split;intros[hj[hfit he]];split;[exact hj| |exact hj|];split.
  - apply(InductiveValueTransfer.spineFit_transfer C M H cval cval' env env' phi phi' _ (fields_read m hm _ (nth_In _ _ hj))xs _ _ frame_eq);exact hfit.
  - rewrite <-(levels m hm),<-(InductiveValueTransfer.indexValue_transfer C M H cval cval' env env' phi phi' _ (results_read m hm j)_ _ (u m)
      (InductiveValueTransfer.consList_frameEq xs _ _ frame_eq));exact he.
  - apply(InductiveValueTransfer.spineFit_transfer C M H cval cval' env env' phi phi' _ (fields_read m hm _ (nth_In _ _ hj))xs _ _ frame_eq);exact hfit.
  - rewrite(levels m hm),(InductiveValueTransfer.indexValue_transfer C M H cval cval' env env' phi phi' _ (results_read m hm j)_ _ (u' m)
      (InductiveValueTransfer.consList_frameEq xs _ _ frame_eq));exact he.
Qed.
Lemma decode_eq:forall z e,
  ConstructorDecoding.Dec C M H cval env phi w k u indices frame fields results z e<->
  ConstructorDecoding.Dec C M H cval' env' phi' w k u' indices' frame' fields results z e.
Proof.
  intros z[m[j xs]];unfold ConstructorDecoding.Dec;cbn[fst snd];split;intros[hm[i[hi[hf hz]]]];
    split;[exact hm| |exact hm|];exists i;split;[rewrite <-indices_eq by exact hm;exact hi| |rewrite indices_eq by exact hm;exact hi|];
    split;[apply(fit_eq m i j xs hm);exact hf|exact hz|apply(fit_eq m i j xs hm);exact hf|exact hz].
Qed.
Lemma path_fit_eq:forall m d l nf ds leaf t,m<k->In d(data m)->
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->TelescopeRecursiveCalls.LeafPath ctx ids(hiAt ctx 0+l)nf ds leaf t->forall xs ys,
  (HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(firstn l xs)(frame carrier))(FlatTelescopeAccessibility.readFields(hiAt ctx 0+l)ds)ys<->
   HoleMonotonicity.SpineFit cval' env' phi'(HoleMonotonicity.consList(firstn l xs)(frame' carrier'))(FlatTelescopeAccessibility.readFields(hiAt ctx 0+l)ds)ys).
Proof.
  intros m d l nf ds leaf t hm hd hn hp xs ys.
  apply(InductiveValueTransfer.spineFit_transfer C M H cval cval' env env' phi phi' _ (proj1(paths_read m d l nf ds leaf t hm hd hn hp)));
    apply(InductiveValueTransfer.consList_frameEq);exact frame_eq.
Qed.
Lemma path_index_eq:forall m d l kind t nf ds leaf,m<k->In d(data m)->
  nth_error(FlatBlockAccessibility.datumKinds d)l=Some kind->FlatFieldTelescope.Targets kind t->
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->TelescopeRecursiveCalls.LeafPath ctx ids(hiAt ctx 0+l)nf ds leaf t->forall xs ys,
  TelescopeRecursiveCalls.indexAt C M H cval env phi ctx u ids params carrier l ds leaf t xs ys=
  TelescopeRecursiveCalls.indexAt C M H cval' env' phi' ctx u' ids params carrier' l ds leaf t xs ys.
Proof.
  intros m d l kind t nf ds leaf hm hd hk ht hn hp xs ys;unfold TelescopeRecursiveCalls.indexAt.
  rewrite(levels t(targets m d l kind t nf hm hd hk ht hn));apply(InductiveValueTransfer.indexValue_transfer C M H cval cval' env env' phi phi').
  - exact(proj2(paths_read m d l nf ds leaf t hm hd hn hp)).
  - apply(InductiveValueTransfer.consList_frameEq);exact frame_eq.
Qed.
Lemma calls_eq:forall m j xs,m<k->forall z,
  TelescopeRecursiveCalls.Calls C M H cval env phi ctx w u ids params data(m,(j,xs))z<->
  TelescopeRecursiveCalls.Calls C M H cval' env' phi' ctx w u' ids params data(m,(j,xs))z.
Proof.
  intros m j xs hm z;unfold TelescopeRecursiveCalls.Calls;cbn[fst snd];split;
    intros[d[l[nf[kind[t[ds[leaf[v[ys[hd[hk[ht[hn[hp[hv[hy hz]]]]]]]]]]]]]]]];
    exists d,l,nf,kind,t,ds,leaf,v,ys;split;[exact hd| |exact hd|];split;[exact hk| |exact hk|];
    split;[exact ht| |exact ht|];split;[exact hn| |exact hn|];split;[exact hp| |exact hp|];split;[exact hv| |exact hv|];split.
  - apply(path_fit_eq m d l nf ds leaf t hm(nth_error_In _ _ hd)hn hp);exact hy.
  - rewrite <-(path_index_eq m d l kind t nf ds leaf hm(nth_error_In _ _ hd)hk ht hn hp xs ys);exact hz.
  - apply(path_fit_eq m d l nf ds leaf t hm(nth_error_In _ _ hd)hn hp);exact hy.
  - rewrite(path_index_eq m d l kind t nf ds leaf hm(nth_error_In _ _ hd)hk ht hn hp xs ys);exact hz.
Qed.
Lemma pred_eq:forall m j xs,m<k->
  RecursiveHypothesis.pred C M H cval env phi ctx w u ids params data(m,(j,xs))=
  RecursiveHypothesis.pred C M H cval' env' phi' ctx w u' ids params data(m,(j,xs)).
Proof.
  intros m j xs hm;apply(P.ext H);intro z;unfold RecursiveHypothesis.pred;rewrite !(P.mem_sep M H),union_eq,calls_eq by exact hm;reflexivity.
Qed.
Variables(outLevel:nat)(motives:nat->V)(minors:nat->nat->V)(slots:nat->nat->list RecursiveMinor.Slot).
Hypothesis slots_checked:forall m j d,m<k->nth_error(data m)j=Some d->Forall(RecursiveMinor.SlotOk ctx ids d)(slots m j).
Lemma slot_eq:forall m d xs,m<k->In d(data m)->forall s,RecursiveMinor.SlotOk ctx ids d s->forall g,
  RecursiveMinor.slotValue C M H cval env phi ctx w u ids params data xs g s=
  RecursiveMinor.slotValue C M H cval' env' phi' ctx w u' ids params data xs g s.
Proof.
  intros m d xs hm hd s[hk[ht[hn hp]]]g;unfold RecursiveMinor.slotValue,RecursiveHypothesis.value.
  apply(InductiveValueTransfer.holeFam_transfer C M H cval cval' env env' phi phi').
  - exact(proj1(paths_read m d _ _ _ _ _ hm hd hn hp)).
  - apply(InductiveValueTransfer.consList_frameEq);exact frame_eq.
  - intro ys;unfold RecursiveHypothesis.target;rewrite(path_index_eq m d _ _ _ _ _ _ hm hd hk ht hn hp xs ys);reflexivity.
Qed.
Lemma step_eq:forall z e,ConstructorDecoding.Dec C M H cval env phi w k u indices frame fields results z e->forall g,
  RecursiveMinor.step C M H cval env phi ctx w u ids params data slots minors e g=
  RecursiveMinor.step C M H cval' env' phi' ctx w u' ids params data slots minors e g.
Proof.
  intros z[m[j xs]][hm[i[hi[[hj[hf hidx]]hz]]]]g;cbn[fst snd]in hm,hj.
  assert(hjd:j<length(data m))by(unfold FlatBlockAccessibility.fields in hj;rewrite length_map in hj;exact hj).
  set(d:=nth j(data m)FlatBlockAccessibility.defaultDatum).
  assert(hd:nth_error(data m)j=Some d)by(apply nth_error_nth';exact hjd).
  unfold RecursiveMinor.step,RecursiveMinor.hypotheses;cbn[fst snd];f_equal;f_equal;apply map_ext_in;intros s hs.
  apply(slot_eq m d xs hm(nth_error_In _ _ hd)s);eapply Forall_forall;[exact(slots_checked m j d hm hd)|exact hs].
Qed.
Theorem recursor_transfer:forall z,
  FlatRecursorValue.recursor C M H cval env phi ctx w u ids params data outLevel motives minors slots z=
  FlatRecursorValue.recursor C M H cval' env' phi' ctx w u' ids params data outLevel motives minors slots z.
Proof.
  intro z;unfold FlatRecursorValue.recursor;rewrite <-union_eq.
  apply(GraphRecTransfer.value C M H).
  - intros;apply decode_eq.
  - intros x hx[m[j xs]]he;apply pred_eq;exact(proj1 he).
  - intros;reflexivity.
  - intros x hx e he g;exact(step_eq x e he g).
Qed.
Theorem curried_transfer:forall m,m<k->
  FlatRecursorValue.curried C M H cval env phi ctx w u ids params data outLevel motives minors slots m=
  FlatRecursorValue.curried C M H cval' env' phi' ctx w u' ids params data outLevel motives minors slots m.
Proof.
  intros m hm;unfold FlatRecursorValue.curried,CurriedIndexRecursor.value;
    apply(InductiveValueTransfer.holeFam_transfer C M H cval cval' env env' phi phi');[apply indices_read;exact hm|intro i;reflexivity|].
  intro xs;rewrite(carrier_eq m hm),(levels m hm);apply lamV_congr;intros x hx;apply recursor_transfer.
Qed.
End Transfer.
End RecursorValueTransfer.
Print Assumptions RecursorValueTransfer.recursor_transfer.
Print Assumptions RecursorValueTransfer.curried_transfer.
