(** Universe identity for the actual two-environment recursor value.
    The checked graph and generated prefix have separate constant readers;
    each uses its own extensionality law, and all finite level-support
    requirements remain explicit. No model fields or primitive laws change. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping FlatPosMono FlatTeleAcc FlatBlockAccess HoleMono HoleFrame InductiveValueTransfer
  FlatFieldTelescope TelescopeRecursiveCalls RecursiveMinor FrozenBlockRecursor FrozenRecursorTransfer
  RecursivePathSupport DeclaredValueLevels RecursorReadingInvariance SourceFrame SourceRecursorTargets.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFrozenInvariance.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Declared.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval prefix_cval:Name->(Name->nat)->V)(env prefix_env:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(ks:list Name)
  (sort elim:Level)(isorts:nat->Level)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (base:nat->V)(prefix:list Expr)(motivePos:nat->nat)(minorPos:nat->nat->nat)
  (slots:nat->nat->list RecursiveMinor.Slot).
Local Abbreviation k:=(length(ctxNames ctx)).
Hypothesis congr:forall c psi psi',(forall n,psi n=psi' n)->cval c psi=cval c psi'.
Hypothesis prefix_congr:forall c psi psi',(forall n,psi n=psi' n)->prefix_cval c psi=prefix_cval c psi'.
Hypothesis sort_defined:Level_allParamsDefined ks sort=true.
Hypothesis elim_defined:Level_allParamsDefined ks elim=true.
Hypothesis indices_defined:forall q,q<k->Level_allParamsDefined ks(isorts q)=true.
Hypothesis support:DeclaredValueLevels.Support ks ctx ids data prefix.
Hypothesis normal_frame:forall dep e nf,SourceFrame.Frame dep e->opWhnf ops env dep e=ret nf->SourceFrame.Frame dep nf.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis framed:forall m,m<k->forall d,In d(data m)->SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis slots_checked:forall m j d,m<k->nth_error(data m)j=Some d->Forall(RecursiveMinor.SlotOk ctx ids d)(slots m j).
Theorem value_identity:forall m,m<k->
  FrozenBlockRecursor.value C M H cval prefix_cval env prefix_env(Level_substFn phi ks(map LParam ks))ctx
    (Level_eval(Level_substFn phi ks(map LParam ks))sort)(fun q=>Level_eval(Level_substFn phi ks(map LParam ks))(isorts q))ids data base prefix
    (Level_eval(Level_substFn phi ks(map LParam ks))elim)motivePos minorPos slots m=
  FrozenBlockRecursor.value C M H cval prefix_cval env prefix_env phi ctx(Level_eval phi sort)(fun q=>Level_eval phi(isorts q))ids data base prefix
    (Level_eval phi elim)motivePos minorPos slots m.
Proof.
  intros m hm;rewrite(DeclaredValueLevels.level_identity ks sort sort_defined phi),(DeclaredValueLevels.level_identity ks elim elim_defined phi).
  destruct support as[hp hi hf hr].
  apply(FrozenRecursorTransfer.value_transfer C M H cval cval env env _ phi ctx(Level_eval phi sort)_ _ ids data).
  - intros q hq;apply DeclaredValueLevels.level_identity;apply indices_defined;exact hq.
  - intros q hq;apply(DeclaredValueLevels.fields_read C M H cval env ks congr);exact(hi q hq).
  - intros q hq fs hfs;apply(DeclaredValueLevels.fields_read C M H cval env ks congr);exact(hf q hq fs hfs).
  - intros q hq j;apply(DeclaredValueLevels.fields_read C M H cval env ks congr);exact(hr q hq j).
  - intros q d l nf ds leaf t hq hd hn hpath.
    assert(hnorm:allLevelParamsDefined ks(readAt(hiAt ctx 0+l)nf)=true).
    { apply(hf q hq(FlatBlockAccessibility.normalFields ctx d));[unfold FlatBlockAccessibility.fields;apply in_map;exact hd|exact(RecursivePathSupport.normal_field ctx d l nf hn)]. }
    destruct(RecursivePathSupport.defined_path ks ctx _ _ _ _ (proj1 hpath)hnorm)as[hds hleaf].
    split;apply(DeclaredValueLevels.fields_read C M H cval env ks congr);assumption.
  - exact(SourceRecursorTargets.checked ops env ctx ids data normal_frame checked framed arity).
  - apply(DeclaredValueLevels.fields_read C M H prefix_cval prefix_env ks prefix_congr);exact hp.
  - exact slots_checked.
  - exact hm.
Qed.
Theorem value_phi_congr:forall phi',(forall n,phi n=phi' n)->forall m,m<k->
  FrozenBlockRecursor.value C M H cval prefix_cval env prefix_env phi ctx
    (Level_eval phi sort)(fun q=>Level_eval phi(isorts q))ids data base prefix
    (Level_eval phi elim)motivePos minorPos slots m=
  FrozenBlockRecursor.value C M H cval prefix_cval env prefix_env phi' ctx
    (Level_eval phi' sort)(fun q=>Level_eval phi'(isorts q))ids data base prefix
    (Level_eval phi' elim)motivePos minorPos slots m.
Proof.
  intros phi' he m hm;rewrite(Level_eval_phi_congr phi phi' sort he),(Level_eval_phi_congr phi phi' elim he).
  apply(FrozenRecursorTransfer.value_transfer C M H cval cval env env phi phi' ctx(Level_eval phi' sort)_ _ ids data).
  - intros q hq;apply Level_eval_phi_congr;exact he.
  - intros q hq e hi rho;apply interp_phi_congr;assumption.
  - intros q hq fs hf e hi rho;apply interp_phi_congr;assumption.
  - intros q hq j e hi rho;apply interp_phi_congr;assumption.
  - intros q d l nf ds leaf t hq hd hn hpath;split;intros e hi rho;apply interp_phi_congr;assumption.
  - exact(SourceRecursorTargets.checked ops env ctx ids data normal_frame checked framed arity).
  - intros e hi rho;apply interp_phi_congr;assumption.
  - exact slots_checked.
  - exact hm.
Qed.
End Declared.
End SourceFrozenInvariance.
Print Assumptions SourceFrozenInvariance.value_identity.
Print Assumptions SourceFrozenInvariance.value_phi_congr.
