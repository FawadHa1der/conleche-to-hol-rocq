(** Fresh nested groups preserve full restored table scope. Stored raw
    scopes and actual instantiation runs derive every new crest frame;
    truncating a cached-root stack preserves the progressive discipline. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FlatPosMono SourceFrame SourceScopes SourceFramedReading
  NestContainerFrames NestContainerGeometry NestedFrameDerivation NestedPosDeriv NestedProgressiveScopes
  SourceCallImages NestedTableFields.
Import ListNotations.
Unset Implicit Arguments.
Module NestedTableFrames.
Import BlockInstallation BlockPositivity FlatPositivityMono NestedPositivity NestedTableFields.
Section Frames.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx)(rec:Walk).
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis callback:WalkScoped ctx rec.
Hypothesis parameters:Forall(Scoped(ctxNumParams ctx))(ctxParams ctx).
Theorem frame:forall prog us ds grp st out,
  nestFrame ctx ops env rec prog(hiAt ctx(length prog))us ds(length ds)grp st=ret out->
  Forall(SourceFrame.Frame(hiAt ctx(length prog)))ds->
  Forall(fun p=>SourceFrame.Frame(hiAt ctx(length prog))(snd p))grp->
  SourceCallImages.Progressive ctx prog->StateScoped ctx st->StateScoped ctx out.
Proof.
  intros prog us ds grp st out run params members progressive table;unfold nestFrame in run.
  apply bind_ok in run as[ty[inferred run]];apply bind_ok in run as[cs[collected run]];
    apply bind_ok in run as[[normals final][walk run]];inversion run;subst out.
  eapply(NestedTableFields.constructors ctx ops env(fun _=>rec)(fun _=>callback)parameters).
  - exact walk.
  - symmetry;apply NestedFrameDerivation.progress_height.
  - apply NestedProgressiveScopes.group;[exact progressive|].
    apply Forall_forall;intros e inside;exact(SourceFramedReading.scope _ _(proj1(Forall_forall _ _)params e inside)).
  - exact(NestedFrameDerivation.crests env ctx scopes lookup _ us ds grp cs collected params members).
  - exact table.
Qed.
Theorem fresh:forall prog kb n us ds np cty ni st kind out,
  nestContNew ctx ops env rec prog kb n us ds np cty st=ret(kind,out)->np=length ds->
  nestInstType ctx(hiAt ctx(length prog))(mkNestKey n us ds)=ret(ni,cty)->
  Forall(SourceFrame.Frame(hiAt ctx(length prog)))ds->
  SourceCallImages.Progressive ctx prog->StateScoped ctx st->StateScoped ctx out.
Proof.
  intros prog kb n us ds np cty ni st kind out run count checked params progressive table;subst np.
  unfold nestContNew in run;apply bind_ok in run as[grp[grown run]];
    apply bind_ok in run as[mid[walk run]];inversion run;subst kind out.
  pose proof(NestContainerGeometry.parameters ctx prog ds params)as smallParams.
  assert(smallProgressive:SourceCallImages.Progressive ctx(nestWalkStack ctx prog ds)).
  { unfold nestWalkStack;destruct(rootParams ctx ds);[apply NestedProgressiveScopes.empty|exact progressive]. }
  assert(members:Forall(fun p=>SourceFrame.Frame(hiAt ctx(length(nestWalkStack ctx prog ds)))(snd p))grp).
  { eapply(NestContainerFrames.grow env ctx scopes lookup);[exact smallParams| |exact grown].
    constructor;[|constructor].
    exact(NestContainerGeometry.instantiate env ctx scopes lookup _ _ (mkNestKey n us ds)ni cty smallParams checked). }
  exact(frame _ us ds grp _ mid walk smallParams members smallProgressive table).
Qed.
Theorem key:forall prog kb n us ds np cty ni st kind out,
  nestContKey ctx ops env rec prog kb n us ds np cty st=ret(kind,out)->np=length ds->
  nestInstType ctx(hiAt ctx(length prog))(mkNestKey n us ds)=ret(ni,cty)->
  Forall(SourceFrame.Frame(hiAt ctx(length prog)))ds->
  SourceCallImages.Progressive ctx prog->StateScoped ctx st->StateScoped ctx out.
Proof.
  intros prog kb n us ds np cty ni st kind out run count checked params progressive table.
  unfold nestContKey in run;destruct(existsb _ (stateActive st));[discriminate|].
  destruct(rootParams ctx ds&&existsb _ (stateKeys st));[inversion run;subst;exact table|].
  exact(fresh prog kb n us ds np cty ni st kind out run count checked params progressive table).
Qed.
End Frames.
End NestedTableFrames.
Print Assumptions NestedTableFrames.key.
