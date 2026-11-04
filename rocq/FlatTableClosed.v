(** Restored constructor table closure from actual retained positivity
    derivations. This supplies the syntactic table premise for accepted
    prefix scope, using the same original scoped crest and whnf-reading
    interfaces already needed by the LFP construction. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping FlatPosMono FieldInvariants FieldWalkFacts U4Slots FlatBlockAccess CtorDataExtraction FlatRecordedData
  GeneratedPrefixClosed RestoredCtorReading BlockParameterValues.
Import ListNotations.
Unset Implicit Arguments.
Module FlatTableClosed.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono GeneratedPrefixClosed.
Lemma replace_bound:forall f,(forall i x,f i=Some x->Closed x)->forall e,bvarBound(replaceFVars f e)=bvarBound e.
Proof.
  intros f hf e;induction e;cbn[replaceFVars bvarBound];try reflexivity;
    try rewrite IHe;try rewrite IHe1,IHe2;try rewrite IHe3;try reflexivity.
  destruct(f n)as[x|]eqn:hh;[exact(hf n x hh)|reflexivity].
Qed.
Lemma images_closed:forall ctx,Forall Closed(ctxParams ctx)->forall i x,nestHoleImg ctx[]i=Some x->Closed x.
Proof.
  intros ctx hp i x hi;cbn[nestHoleImg]in hi;destruct((ctxNumParams ctx<=?i)&&(i<?hiAt ctx 0));try discriminate;
    inversion hi;subst x;apply apps_closed;[reflexivity|exact hp].
Qed.
Section Table.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(holes:list Expr).
Hypothesis whnf:WhnfTypeReading cval env phi ops.
Hypothesis params_closed:Forall Closed(ctxParams ctx).
Theorem record_closed:forall ca out d,ConstructorDataExtraction.DatumMatches ops env ctx holes ca out d->
  Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->Closed(nfType(FlatRecordedData.record ctx ca d)).
Proof.
  intros ca out d[[hdr hguards]hrest]hs.
  destruct(ConstructorFieldInvariants.fieldsD_scoped C M H cval env phi ops ctx[]whnf _ _ _ _ _ _ _ hdr hs)as[_[hfields hleaf]].
  destruct(ConstructorFieldWalk.fieldsD_lengths ops env ctx[]_ _ _ _ _ _ _ hdr)as[_[_ hlen]].
  unfold FlatRecordedData.record,nestCtorNf;cbn[nfType];unfold Closed;rewrite replace_bound by exact(images_closed ctx params_closed).
  apply(proj2(RestoredCtorReading.closed_telescope_scope _ _ _ hfields ltac:(rewrite hlen;exact hleaf))).
Qed.
Theorem group_closed:forall cs outs ds,
  ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env ctx holes)cs outs ds->
  (forall d,In d ds->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d))->
  Forall(fun e=>Closed(nfType e))(FlatRecordedData.group ctx cs ds).
Proof.
  intros cs outs ds ht;induction ht;intro hs;cbn[FlatRecordedData.group];[constructor|constructor].
  - exact(record_closed x y z H0(hs z(or_introl eq_refl))).
  - apply IHht;intros d hd;exact(hs d(or_intror hd)).
Qed.
Theorem block_closed:forall cs outs ds,
  ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env ctx holes))cs outs ds->
  (forall d,In d(concat ds)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d))->
  Forall(fun e=>Closed(nfType e))(FlatRecordedData.block ctx cs ds).
Proof.
  intros cs outs ds ht;induction ht;intro hs;cbn[FlatRecordedData.block];[constructor|apply Forall_app;split].
  - apply(group_closed x y z H0);intros d hd;apply hs;apply in_or_app;left;exact hd.
  - apply IHht;intros d hd;apply hs;apply in_or_app;right;exact hd.
Qed.
Theorem block_closed_bounded:forall cs outs ds,
  ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env ctx holes))cs outs ds->
  length ds<=length(ctxNames ctx)->
  (forall m,m<length(ctxNames ctx)->forall d,In d(nth m ds[])->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d))->
  Forall(fun e=>Closed(nfType e))(FlatRecordedData.block ctx cs ds).
Proof.
  intros cs outs ds ht hl hs;apply(block_closed cs outs ds ht);intros d hd;
    apply in_concat in hd as[group[hgroup hd]];apply In_nth_error in hgroup as[m hm].
  apply(hs m);[assert(m<length ds)by(apply nth_error_Some;rewrite hm;discriminate);lia|rewrite(nth_error_nth _ _ []hm);exact hd].
Qed.
End Table.
End FlatTableClosed.
Print Assumptions FlatTableClosed.block_closed_bounded.
