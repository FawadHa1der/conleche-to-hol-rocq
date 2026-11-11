(** A False theorem cannot occur at any prefix of an accepted actual
    source trace whose executed general blocks have the constructed
    flat/own presentations. The model is built from empty, including
    previously accepted general blocks; no prefix model is supplied. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend
  BlockInstall HoleAcc CoreReduction CoreKnot SourceKnot SourceValues SourceServices
  NatWfChecks SourceFoundation SourceFlatScope SourceFlatFoundation SourceCheckDecl.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFlatFalse.
Import BlockInstallation CoreReduction CoreKnot.
Section FalseRecord.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(fuel:nat)(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Let r:=pureKnot mode fuel.
Let ops:=checkerOps r.
Hypothesis verified:verifiedChecks mode=true.
Theorem value_impossible:forall env(model:EnvModel env),SourceFoundation.Holds C M H env model->
  forall cv value,cv_type cv=EConst falseName[]->checkConstantVal ops env cv=ret tt->
  SourceValues.checkValue ops env cv value=ret tt->False.
Proof.
  intros env model old cv value ht hc hv.
  set(calls:=fun phi=>SourceFoundation.pure C M H env model old phi fuel mode verified).
  destruct(@SourceServices.checked_type V ST env model r calls cv hc(fun _=>0)(fun _=>empty))as[hw hty].
  pose proof(proj2(@SourceValues.value_typed V ST env model r calls cv value hc hv(fun _=>0)(fun _=>empty)))as hmem.
  rewrite ht in hw,hmem;cbn[WellDenoted interp]in hw,hmem;destruct hw as[fc[hf hl]].
  rewrite hf in hmem;rewrite(@em_false_empty V ST env model fc _ hf)in hmem;exact(not_mem_empty hmem).
Qed.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem fold_no_false:forall ds env(model:EnvModel env)out,
  SourceFoundation.Holds C M H env model->SourceFlatScope.trace mode ops pins env ds=true->
  SourceCheckDecl.fold mode ops pins env ds=ret out->
  forall cv value,cv_type cv=EConst falseName[]->~In(DeclThm cv value)ds.
Proof.
  induction ds as[|d ds ih];intros env model out old scope run cv value ht member;[contradiction|].
  apply bind_ok in run as[next[step rest]].
  destruct(SourceFlatScope.cons _ _ _ _ _ _ _ scope step)as[here tail].
  destruct member as[he|member].
  - subst d;destruct(SourceCheckDecl.theorem_run mode ops pins env cv value next step)as[hc hv].
    destruct(SourceValues.theorem_run ops env cv value next hv)as[hvalue more].
    exact(value_impossible env model old cv value ht hc hvalue).
  - destruct(SourceFlatFoundation.step C M H fuel mode pins verified OccChoice TupleExt TreeMeta
      env model old d next here step)as[nextModel nextState].
    exact(ih next nextModel out nextState tail rest cv value ht member).
Qed.
Theorem rejected:forall ds cv value,SourceFlatScope.trace mode ops pins Env_empty ds=true->
  In(DeclThm cv value)ds->cv_type cv=EConst falseName[]->
  exists error,SourceCheckDecl.checkDeclsPure mode ops pins ds=inl error.
Proof.
  intros ds cv value scope member ht;destruct(SourceCheckDecl.checkDeclsPure mode ops pins ds)as[error|out]eqn:run;
    [exists error;reflexivity|].
  exfalso;exact(fold_no_false ds Env_empty(@EnvModel_empty V ST)out(SourceFoundation.empty C M H)scope run cv value ht member).
Qed.
End FalseRecord.
End SourceFlatFalse.
Print Assumptions SourceFlatFalse.rejected.
