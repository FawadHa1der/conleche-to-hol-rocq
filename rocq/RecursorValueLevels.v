(** The actual full recursor assignment respects pointwise equality of
    universe valuations, as required by EnvModel. No equality of valuation
    functions or functional extensionality is used. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping FlatPosMono FlatBlockAccess RecursiveMinor CurriedBlockRecursor CurriedRecursorTransfer RecursorReadingInvariance.
Import ListNotations.
Unset Implicit Arguments.
Module RecursorValueLevels.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Levels.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(ops:CheckerOps)(ctx:NestCtx)
  (sort elim:Level)(isorts:nat->Level)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (base:nat->V)(prefix:list Expr)(motivePos:nat->nat)(minorPos:nat->nat->nat)
  (slots:nat->nat->list RecursiveMinor.Slot).
Local Abbreviation k:=(length(ctxNames ctx)).
Hypothesis congr:forall c psi psi',(forall n,psi n=psi' n)->cval c psi=cval c psi'.
Hypothesis whnf:forall phi,WhnfTypeReading cval env phi ops.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis slots_checked:forall m j d,m<k->nth_error(data m)j=Some d->Forall(RecursiveMinor.SlotOk ctx ids d)(slots m j).
Theorem value_congr:forall phi phi',(forall n,phi n=phi' n)->forall m,m<k->
  CurriedBlockRecursor.value C M H cval env phi ctx(Level_eval phi sort)(fun q=>Level_eval phi(isorts q))ids data base prefix
    (Level_eval phi elim)motivePos minorPos slots m=
  CurriedBlockRecursor.value C M H cval env phi' ctx(Level_eval phi' sort)(fun q=>Level_eval phi'(isorts q))ids data base prefix
    (Level_eval phi' elim)motivePos minorPos slots m.
Proof.
  intros phi phi' he m hm;rewrite(Level_eval_phi_congr phi phi' sort he),(Level_eval_phi_congr phi phi' elim he).
  apply(CurriedRecursorTransfer.value_transfer C M H cval cval env env phi phi' ctx(Level_eval phi' sort)_ _ ids data).
  - intros;apply Level_eval_phi_congr;exact he.
  - intros q hq e hi rho;apply interp_phi_congr;assumption.
  - intros q hq fs hf e hi rho;apply interp_phi_congr;assumption.
  - intros q hq j e hi rho;apply interp_phi_congr;assumption.
  - intros;split;intros e hi rho;apply interp_phi_congr;assumption.
  - exact(RecursorReadingInvariance.checked_targets C M H cval env phi ops ctx ids data(whnf phi)checked scoped arity).
  - intros e hi rho;apply interp_phi_congr;assumption.
  - exact slots_checked.
  - exact hm.
Qed.
End Levels.
End RecursorValueLevels.
Print Assumptions RecursorValueLevels.value_congr.
