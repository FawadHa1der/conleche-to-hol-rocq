(** Positive LFP carrier members have an actual constructor shape.
    In particular the off-domain empty and proof-point values cannot be
    mistaken for constructor members. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping FlatPosMono HoleMono HoleAcc HoleFrame Access FlatTeleAcc FlatBlockAccess FlatRecursor
  IndexedCtor ConstructorDecoding TaggedSum TupleTower UnionRec.
Import ListNotations.
Unset Implicit Arguments.
Module PositiveCarrierShape.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Decoding.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Local Abbreviation fields:=(FlatBlockAccessibility.fields ctx data).
Local Abbreviation results:=(FlatBlockAccessibility.results ctx data).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Hypothesis whnf:WhnfTypeReading cval env phi ops.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis graded:forall m,m<k->forall d,In d(data m)->GradedOn cval env phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis sized:forall m,m<k->forall d,In d(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi w rel
  (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem shape:forall m idx x,w<>0->m<k->idx ∈ˢ indices m->x ∈ˢ P.app C M(carrier m)idx->
  exists j xs,x=IndexedConstructors.injection C M w j xs.
Proof.
  intros m idx x hw hm hi hx.
  assert(hmem:UnionRecursion.tagged C M m idx x ∈ˢ UnionRecursion.unionSet C M k indices carrier)
    by(apply(UnionRecursion.tagged_mem C M H);assumption).
  destruct(ConstructorDecoding.cover C M H cval env phi w k u indices frame fields results
    (FlatRecursor.closed C M H cval env phi ops ctx w u ids params data whnf checked scoped graded sized arity OccChoice TupleExt TreeMeta)
    (FlatRecursor.mono C M H cval env phi ops ctx w u ids params data whnf checked scoped graded sized arity OccChoice)
    (FlatRecursor.maps C M H cval env phi ops ctx w u ids params data whnf checked scoped graded sized)_ hmem)as[[m'[j ys]]hd].
  destruct hd as[hm'[idx'[hi'[hfit he]]]];cbn[fst snd]in he.
  apply(UnionRecursion.tagged_inj C M H)in he as[_[_ hinj]];exists j,ys;exact hinj.
Qed.
Theorem proper:forall m idx x,w<>0->m<k->idx ∈ˢ indices m->x ∈ˢ P.app C M(carrier m)idx->
  x<>P.empty C M /\ x<>P.pt C M.
Proof.
  intros m idx x hw hm hi hx;destruct(shape m idx x hw hm hi hx)as[j[ys ->]];destruct w;[contradiction|].
  split;[apply(P.kpair_ne_empty M H)|intro he;exact(P.pt_ne_kpair M H _ _ (eq_sym he))].
Qed.
End Decoding.
End PositiveCarrierShape.
Print Assumptions PositiveCarrierShape.proper.
