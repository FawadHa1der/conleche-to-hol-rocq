(** The recorded raw former syntax and actual group-instantiation runs
    establish all bindings of a nested constructor's source context. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity SourceFrame SourceVariableBindings SourceOpenBindings NestedPosDeriv
  NestedIndexSyntax NestedSourceBindings StoredLfpDatum StoredFormerSyntax StoredConstructorReading StoredContainerGroup.
Import ListNotations.
Unset Implicit Arguments.
Module StoredNestedBindings.
Import BlockInstallation BlockPositivity SourceFrame SourceVariableBindings SourceOpenBindings.
Section Syntax.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Theorem rows:forall vars us ds grp,
  StoredContainerGroup.Facts ctx datum(length vars)us ds grp->
  Forall(Frame(length vars))ds->Forall(Known vars)ds->
  forall p,In p grp->Frame(length vars)(snd p)/\Known vars(snd p).
Proof.
  intros vars us ds grp group frames known p inside.
  destruct(StoredContainerGroup.members _ _ _ _ _ _ group p inside)as[m[bound name]].
  destruct(StoredFormerSyntax.telescope env cval datum syntax m bound)
    as[cv[caps[entry[bounded[closed rest]]]]].
  assert(rawbound:bvarBound(cv_type cv)=0)by(pose proof(proj1(bounded_spec _ 0)bounded);lia).
  destruct(StoredContainerGroup.instantiated _ _ _ _ _ _ group p inside)as[ni run].
  destruct(NestedIndexSyntax.checked ctx(length vars)(mkNestKey(fst p)us ds)ni(snd p)run)
    as[cv'[caps'[s[entry'[arity[strip[instantiate rest']]]]]]].
  cbn[keyName keyLevels keyArgs]in entry',instantiate.
  rewrite lookup,name,entry in entry';inversion entry';subst cv' caps'.
  exact(NestedSourceBindings.annotation vars ds(cv_lparams cv)us(cv_type cv)(snd p)closed rawbound frames known instantiate).
Qed.
Theorem crest:forall vars us ds grp c j cv np nf result,
  StoredContainerGroup.Facts ctx datum(length vars)us ds grp->
  StoredConstructorReading.Entry C M H datum env c j cv np nf->
  Bound vars->Forall(Frame(length vars))ds->Forall(Known vars)ds->
  nestCrest(map fst grp)us ds(NestedPositivity.grpHoles(length vars)grp)
    (instantiateLevels(cv_lparams cv)us(cv_type cv))=Some result->
  Bound(vars++NestedPositivity.grpHoles(length vars)grp)/\
  Frame(length vars+length grp)result/\Known(vars++NestedPositivity.grpHoles(length vars)grp)result.
Proof.
  intros vars us ds grp c j cv np nf result group stored bound frames known run.
  pose proof(rows vars us ds grp group frames known)as annotations;split.
  - apply NestedSourceBindings.append;assumption.
  - apply(NestedSourceBindings.crest vars grp ds(map fst grp)us(cv_lparams cv)(cv_type cv)result bound annotations frames known
      (length_map fst grp)(StoredConstructorReading.closed C M H datum env c j cv np nf stored));[|exact run].
    pose proof(proj1(bounded_spec _ 0)(StoredConstructorReading.bounded C M H datum env c j cv np nf stored));lia.
Qed.
End Syntax.
End StoredNestedBindings.
Print Assumptions StoredNestedBindings.crest.
