(** Root and outside-seed walks inherit the complete actual table scope
    theorem. The callback is the real fueled positivity implementation;
    no constructor table coverage or semantic conclusion is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FlatPosMono SourceFrame SourceScopes
  NestStoredConstructors NestedRootDerivation NestedSeedDerivation NestedProgressiveScopes
  NestedTableFields NestedTableFrames NestedTableRun.
Import ListNotations.
Unset Implicit Arguments.
Module NestedTableRoots.
Import BlockInstallation BlockPositivity FlatPositivityMono NestedTableFields.
Section Roots.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis parameters:Forall(Scoped(ctxNumParams ctx))(ctxParams ctx).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceFrame.Frame d e->SourceFrame.Frame d nf.
Theorem groups:forall css holes st normals out,
  nestRoot ops env ctx holes css st=ret(normals,out)->length(ctxNames ctx)=length holes->
  Forall(Forall(fun q=>NestStoredConstructors.Closed(fst q)))css->
  Forall(SourceFrame.Frame(hiAt ctx 0))(ctxParams ctx++holes)->StateScoped ctx st->StateScoped ctx out.
Proof.
  induction css as[|cs css IH];intros holes st normals out run count closed images table.
  - cbn[nestRoot]in run;inversion run;subst;exact table.
  - inversion closed as[|? ? headClosed tailClosed];subst;cbn[nestRoot]in run.
    apply bind_ok in run as[[head mid][walk run]];apply bind_ok in run as[[tail final][later run]];inversion run;subst normals out.
    apply(IH holes mid tail final later count tailClosed images).
    exact(NestedTableFields.constructors ctx ops env(fun crest=>nestPos ops env ctx(whnfWalkFuel crest))
      (fun crest=>NestedTableRun.run ops env ctx scopes lookup parameters normal(whnfWalkFuel crest))parameters
      cs[](hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes st head mid walk eq_refl
      (NestedProgressiveScopes.empty ctx)(NestedRootDerivation.crests _ _ _ _ _ _ count headClosed images)table).
Qed.
Theorem seeds:forall seeds st out,
  Forall(fun q=>NestedSeedDerivation.Input ctx(fst q)(snd q))seeds->
  nestSeeds ops env ctx seeds st=ret out->StateScoped ctx st->StateScoped ctx out.
Proof.
  induction seeds as[|[key np]seeds IH];intros st out inputs run table.
  - cbn[nestSeeds]in run;inversion run;subst;exact table.
  - inversion inputs as[|? ? input rest];subst;cbn[nestSeeds]in run.
    apply bind_ok in run as[[ni ty][checked run]];apply bind_ok in run as[[kind mid][called tail]].
    destruct input as[count[outside[nonquot[container[frames leaves]]]]].
    apply(IH mid out rest tail).
    destruct key as[n us ds];cbn[keyName keyLevels keyArgs]in *.
    eapply(NestedTableFrames.key ops env ctx _ scopes lookup
      (NestedTableRun.run ops env ctx scopes lookup parameters normal _)parameters).
    + exact called.
    + exact count.
    + exact checked.
    + exact frames.
    + apply NestedProgressiveScopes.empty.
    + exact table.
Qed.
End Roots.
End NestedTableRoots.
Print Assumptions NestedTableRoots.seeds.
