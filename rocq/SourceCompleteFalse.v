(** Every prefix of an accepted source fold has the constructed persistent
    foundation. Consequently no accepted theorem record can assert False,
    including after unrestricted nested inductives and quotient declarations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend
  BlockInstall HoleAcc CoreReduction CoreKnot SourceValues NatWfChecks SourceFoundation
  SourceStoredFoundation SourceSignedFoundation SourceCapableFoundation SourceCompleteFold
  SourceFlatFalse SourceCheckDecl.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCompleteFalse.
Import BlockInstallation CoreReduction CoreKnot.
Section Rejection.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(fuel:nat)(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Let ops:=checkerOps(pureKnot mode fuel).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem fold_no_false:forall ds env(model:EnvModel env)out,
  SourceCapableFoundation.State C M H env model->
  SourceCheckDecl.fold mode ops pins env ds=ret out->
  forall cv value,cv_type cv=EConst falseName[]->~In(DeclThm cv value)ds.
Proof.
  induction ds as[|d ds ih];intros env model out old run cv value ht member;[contradiction|].
  apply bind_ok in run as[next[step rest]].
  destruct member as[he|member].
  - subst d;destruct(SourceCheckDecl.theorem_run mode ops pins env cv value next step)as[hc hv].
    destruct(SourceValues.theorem_run ops env cv value next hv)as[hvalue more].
    exact(SourceFlatFalse.value_impossible C M H fuel mode verified env model
      (SourceStoredFoundation.foundation C M H env model
        (SourceSignedFoundation.stored C M H env model(SourceCapableFoundation.signed C M H env model old)))
      cv value ht hc hvalue).
  - destruct(SourceCompleteFold.step C M H fuel mode pins verified OccChoice TupleExt TreeMeta
      env model old d next step)as[nextModel[nextState]].
    exact(ih next nextModel out nextState rest cv value ht member).
Qed.
Theorem rejected:forall ds cv value,
  In(DeclThm cv value)ds->cv_type cv=EConst falseName[]->
  exists error,SourceCheckDecl.checkDeclsPure mode ops pins ds=inl error.
Proof.
  intros ds cv value member ht;destruct(SourceCheckDecl.checkDeclsPure mode ops pins ds)as[error|out]eqn:run;
    [exists error;reflexivity|].
  exfalso;exact(fold_no_false ds Env_empty(@EnvModel_empty V ST)out
    (SourceCapableFoundation.empty C M H)run cv value ht member).
Qed.
End Rejection.
End SourceCompleteFalse.
Print Assumptions SourceCompleteFalse.fold_no_false.
Print Assumptions SourceCompleteFalse.rejected.
