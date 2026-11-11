(** Actual root walk outputs are exactly the ordered nested constructor
    data, with cache provenance preserved between the mutual groups. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame NestStoredConstructors
  NestedPosDeriv NestedPosRecords NestedFieldDerivation NestedConstructorDerivation NestedRootDerivation
  NestedRootData NestedConstructorOutputs.
Import ListNotations.
Unset Implicit Arguments.
Module NestedRootOutputs.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Walk.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx)(holes:list Expr).
Hypothesis derived:forall crest,NestedFieldDerivation.RunDeriv ops env ctx(nestPos ops env ctx(whnfWalkFuel crest)).
Hypothesis hole_count:length(ctxNames ctx)=length holes.
Hypothesis images:Forall(SourceFrame.Frame(hiAt ctx 0))(ctxParams ctx++holes).
Theorem groups:forall css data,Forall2(Forall2(NestedRootData.Matches ops env ctx holes))css data->
  Forall(Forall(fun ca=>NestStoredConstructors.Closed(fst ca)))css->forall st normals out,
  nestRoot ops env ctx holes css st=ret(normals,out)->NestedPosRecords.Cache ops env ctx st->
  normals=map(map(NestedConstructorOutputs.output ctx))data.
Proof.
  intros css data matched;induction matched as[|cs row css data matching matched ih];intros closed st normals out run cached.
  - cbn[nestRoot]in run;inversion run;reflexivity.
  - inversion closed as[|? ? head_closed tail_closed];subst.
    cbn[nestRoot]in run;apply bind_ok in run as[[head mid][walk run]];
      apply bind_ok in run as[[tail final][later run]];inversion run;subst normals out.
    pose proof(NestedRootDerivation.crests(hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes cs
      hole_count head_closed images)as frames.
    pose proof(NestedConstructorOutputs.constructors ops env ctx(fun crest=>nestPos ops env ctx(whnfWalkFuel crest))derived
      cs row holes matching frames st head mid walk cached)as head_equal.
    destruct(NestedConstructorDerivation.constructors ops env ctx(fun crest=>nestPos ops env ctx(whnfWalkFuel crest))derived
      cs[](hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes st head mid walk
      (Nat.le_refl _)ltac:(intros i h impossible;destruct i;discriminate)frames cached)as[mid_cache rest].
    cbn[map];rewrite head_equal,(ih tail_closed mid tail final later mid_cache);reflexivity.
Qed.
End Walk.
End NestedRootOutputs.
Print Assumptions NestedRootOutputs.groups.
