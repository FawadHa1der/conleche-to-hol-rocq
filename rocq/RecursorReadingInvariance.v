(** Full graph-recursion values are invariant under conservative named
    assignments and identity instantiation of declared universe parameters.
    Recursive path support is derived from guards on retained fields; no
    decoder, predecessor, step, or recursor equality is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping FlatPosMono FlatTeleAcc FlatBlockAccess HoleMono HoleFrame InductiveValueTransfer
  FlatFieldTelescope TelescopeRecursiveCalls RecursiveMinor CurriedBlockRecursor CurriedRecursorTransfer
  ReadNameSupport RecursivePathSupport ResolvedReading ResolvedBlockValues DeclaredValueLevels.
Import ListNotations.
Unset Implicit Arguments.
Module RecursorReadingInvariance.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Targets.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum).
Theorem checked_targets:
  WhnfTypeReading cval env phi ops->
  (forall m,m<length(ctxNames ctx)->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d)->
  (forall m,m<length(ctxNames ctx)->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d))->
  (forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m))->
  forall m d l kind t nf,m<length(ctxNames ctx)->In d(data m)->
  nth_error(FlatBlockAccessibility.datumKinds d)l=Some kind->FlatFieldTelescope.Targets kind t->
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->t<length(ctxNames ctx).
Proof.
  intros hw hc hs ha m d l kind t nf hm hd hk ht hn.
  exact(proj1(TelescopeRecursiveCalls.checked_leaf_path C M H cval env phi ops ctx ids data hw hc hs ha m d l kind t nf hm hd hk ht hn)).
Qed.
End Targets.
Section Growth.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (base:nat->V)(prefix:list Expr)(outLevel:nat)(motivePos:nat->nat)(minorPos:nat->nat->nat)
  (slots:nat->nat->list RecursiveMinor.Slot).
Local Abbreviation k:=(length(ctxNames ctx)).
Hypothesis lookup:ResolvedReading.LookupExt env env'.
Hypothesis values:ResolvedReading.ValuesExt cval cval' env.
Hypothesis support:ResolvedBlockValues.Support env ctx ids data prefix.
Hypothesis whnf:WhnfTypeReading cval env phi ops.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis slots_checked:forall m j d,m<k->nth_error(data m)j=Some d->Forall(RecursiveMinor.SlotOk ctx ids d)(slots m j).
Theorem value_growth:forall m,m<k->
  CurriedBlockRecursor.value C M H cval env phi ctx w u ids data base prefix outLevel motivePos minorPos slots m=
  CurriedBlockRecursor.value C M H cval' env' phi ctx w u ids data base prefix outLevel motivePos minorPos slots m.
Proof.
  intros m hm;destruct support as[hp hi hf hr].
  apply(CurriedRecursorTransfer.value_transfer C M H cval cval' env env' phi phi ctx w u u ids data).
  - intros;reflexivity.
  - intros q hq;apply(ResolvedBlockValues.fields_read C M H cval cval' env env' lookup values);exact(hi q hq).
  - intros q hq fs hfs;apply(ResolvedBlockValues.fields_read C M H cval cval' env env' lookup values);exact(hf q hq fs hfs).
  - intros q hq j;apply(ResolvedBlockValues.fields_read C M H cval cval' env env' lookup values);exact(hr q hq j).
  - intros q d l nf ds leaf t hq hd hn hpath.
    assert(hnorm:ReadNameSupport.resolves env(readAt(hiAt ctx 0+l)nf)=true).
    { apply(hf q hq(FlatBlockAccessibility.normalFields ctx d));[unfold FlatBlockAccessibility.fields;apply in_map;exact hd|exact(RecursivePathSupport.normal_field ctx d l nf hn)]. }
    destruct(RecursivePathSupport.resolved_path env ctx _ _ _ _ (proj1 hpath)hnorm)as[hds hleaf].
    split;apply(ResolvedBlockValues.fields_read C M H cval cval' env env' lookup values);assumption.
  - exact(checked_targets C M H cval env phi ops ctx ids data whnf checked scoped arity).
  - apply(ResolvedBlockValues.fields_read C M H cval cval' env env' lookup values);exact hp.
  - exact slots_checked.
  - exact hm.
Qed.
End Growth.
Section Declared.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(ks:list Name)
  (sort elim:Level)(isorts:nat->Level)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (base:nat->V)(prefix:list Expr)(motivePos:nat->nat)(minorPos:nat->nat->nat)
  (slots:nat->nat->list RecursiveMinor.Slot).
Local Abbreviation k:=(length(ctxNames ctx)).
Hypothesis congr:forall c psi psi',(forall n,psi n=psi' n)->cval c psi=cval c psi'.
Hypothesis sort_defined:Level_allParamsDefined ks sort=true.
Hypothesis elim_defined:Level_allParamsDefined ks elim=true.
Hypothesis indices_defined:forall q,q<k->Level_allParamsDefined ks(isorts q)=true.
Hypothesis support:DeclaredValueLevels.Support ks ctx ids data prefix.
Hypothesis whnf:WhnfTypeReading cval env phi ops.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis slots_checked:forall m j d,m<k->nth_error(data m)j=Some d->Forall(RecursiveMinor.SlotOk ctx ids d)(slots m j).
Theorem value_identity:forall m,m<k->
  CurriedBlockRecursor.value C M H cval env(Level_substFn phi ks(map LParam ks))ctx
    (Level_eval(Level_substFn phi ks(map LParam ks))sort)(fun q=>Level_eval(Level_substFn phi ks(map LParam ks))(isorts q))ids data base prefix
    (Level_eval(Level_substFn phi ks(map LParam ks))elim)motivePos minorPos slots m=
  CurriedBlockRecursor.value C M H cval env phi ctx(Level_eval phi sort)(fun q=>Level_eval phi(isorts q))ids data base prefix
    (Level_eval phi elim)motivePos minorPos slots m.
Proof.
  intros m hm;rewrite(DeclaredValueLevels.level_identity ks sort sort_defined phi),(DeclaredValueLevels.level_identity ks elim elim_defined phi).
  destruct support as[hp hi hf hr].
  apply(CurriedRecursorTransfer.value_transfer C M H cval cval env env _ phi ctx(Level_eval phi sort)_ _ ids data).
  - intros q hq;apply DeclaredValueLevels.level_identity;apply indices_defined;exact hq.
  - intros q hq;apply(DeclaredValueLevels.fields_read C M H cval env ks congr);exact(hi q hq).
  - intros q hq fs hfs;apply(DeclaredValueLevels.fields_read C M H cval env ks congr);exact(hf q hq fs hfs).
  - intros q hq j;apply(DeclaredValueLevels.fields_read C M H cval env ks congr);exact(hr q hq j).
  - intros q d l nf ds leaf t hq hd hn hpath.
    assert(hnorm:allLevelParamsDefined ks(readAt(hiAt ctx 0+l)nf)=true).
    { apply(hf q hq(FlatBlockAccessibility.normalFields ctx d));[unfold FlatBlockAccessibility.fields;apply in_map;exact hd|exact(RecursivePathSupport.normal_field ctx d l nf hn)]. }
    destruct(RecursivePathSupport.defined_path ks ctx _ _ _ _ (proj1 hpath)hnorm)as[hds hleaf].
    split;apply(DeclaredValueLevels.fields_read C M H cval env ks congr);assumption.
  - exact(checked_targets C M H cval env phi ops ctx ids data whnf checked scoped arity).
  - apply(DeclaredValueLevels.fields_read C M H cval env ks congr);exact hp.
  - exact slots_checked.
  - exact hm.
Qed.
End Declared.
End RecursorReadingInvariance.
Print Assumptions RecursorReadingInvariance.value_growth.
Print Assumptions RecursorReadingInvariance.value_identity.
