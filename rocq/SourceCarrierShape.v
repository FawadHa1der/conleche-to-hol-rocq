(** Actual source readings give a constructor presentation for every
    member of the constructed carrier. The retained field fit and exact
    result index are recovered together, including at Prop. Positive
    payload and nonpoint consequences are derived, not assumed by the
    presentation theorem. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping FlatPosMono HoleMono HoleAcc HoleFrame Access FlatTeleAcc FlatBlockAccess FlatRecursor
  IndexedCtor ConstructorDecoding TaggedSum TupleTower UnionRec.
From ConLeche Require Import SourceClaims SourceFramedReading SourceFlatRecursor.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCarrierShape.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Decoding.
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
Local Abbreviation fields:=(FlatBlockAccessibility.fields ctx data).
Local Abbreviation results:=(FlatBlockAccessibility.results ctx data).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis annotated:forall m,m<k->forall d,In d(data m)->SourceFramedReading.On env model phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis sized:forall m,m<k->forall d,In d(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi w rel
  (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem presentation:forall m idx x,m<k->idx ∈ˢ indices m->x ∈ˢ P.app C M(carrier m)idx->
  exists j xs,ConstructorDecoding.Fit C M H cval env phi u frame fields results carrier m idx j xs /\
    x=IndexedConstructors.injection C M w j xs.
Proof.
  intros m idx x hm hi hx.
  assert(hmem:UnionRecursion.tagged C M m idx x ∈ˢ UnionRecursion.unionSet C M k indices carrier)
    by(apply(UnionRecursion.tagged_mem C M H);assumption).
  destruct(ConstructorDecoding.cover C M H cval env phi w k u indices frame fields results
    (SourceFlatRecursor.closed C M H env model phi ops ctx w u ids params data normal checked annotated sized arity OccChoice TupleExt TreeMeta)
    (SourceFlatRecursor.mono C M H env model phi ops ctx w u ids params data normal checked annotated sized arity OccChoice)
    (SourceFlatRecursor.maps C M H env model phi ops ctx w u ids params data normal checked annotated sized)_ hmem)
    as[[m'[j xs]][hm'[idx'[hi'[hfit he]]]]].
  cbn[fst snd]in he,hfit;apply(UnionRecursion.tagged_inj C M H)in he as[hmm[hii hinj]];subst m' idx'.
  exists j,xs;split;assumption.
Qed.
Theorem nonpoint:forall m idx x,m<k->idx ∈ˢ indices m->x ∈ˢ P.app C M(carrier m)idx->x<>pt->w<>0.
Proof.
  intros m idx x hm hi hx hn hz;destruct(presentation m idx x hm hi hx)as[j[xs[hfit he]]].
  subst w;exact(hn he).
Qed.
Theorem proper:forall m idx x,w<>0->m<k->idx ∈ˢ indices m->x ∈ˢ P.app C M(carrier m)idx->
  x<>P.empty C M /\x<>P.pt C M.
Proof.
  intros m idx x hw hm hi hx;destruct(presentation m idx x hm hi hx)as[j[xs[hfit ->]]];destruct w;[contradiction|].
  split;[apply(P.kpair_ne_empty M H)|intro he;exact(P.pt_ne_kpair M H _ _ (eq_sym he))].
Qed.
End Decoding.
End SourceCarrierShape.
Print Assumptions SourceCarrierShape.presentation.
