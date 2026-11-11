(** The actual reached-group accessibility context. Each related side
    carries its own independently typed candidate tuple; stored signature
    reading supplies the source annotations on both sides. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockPositivity OpenTyping HoleMono HoleAcc FlatPosAcc NestedPosDeriv NestedMonoMotive NestedHolePositions
  SourceVariableBindings SourceFrame StoredLfpDatum StoredFormerSignature StoredFormerSyntax
  StoredConstructorReading StoredContainerGroup StoredGroupValues StoredNestedContext
  NestedAccessibilityRelation NestedComparableRelation StoredGroupRelation StoredGroupComparable NestedSubstitutionReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedGroupContext.
Import BlockPositivity.
Section Context.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:StoredConstructorReading.Holds C M H datum env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Variables(vars:list Expr)(prog:list NestHole)(us:list Level)(ds:list Expr)(grp:list(Name*Expr))(lps:list Name).
Hypothesis depth:length vars=hiAt ctx(length prog).
Hypothesis group:StoredContainerGroup.Facts ctx datum(length vars)us ds grp.
Hypothesis frames:Forall(SourceFrame.Frame(length vars))ds.
Local Abbreviation psi:=(UniverseCompare.substFn phi lps us).
Local Abbreviation parameters:=(fun rho=>HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(length vars)rho ds)rho).
Hypothesis checked:forall rho,Sat cval env phi(SourceVariableBindings.ContextOf vars)rho->
  StoredLfpDatum.ParameterSat C M H datum psi(parameters rho)/\
  Forall(fun a=>WellDenoted cval env phi rho(OpenTyping.readAt(length vars)a))ds.
Variables(r:@HoleMonotonicity.FrameRel V).
Hypothesis satisfied:NestedMonoMotive.Satisfied env model phi vars r.
Local Abbreviation relation:=(StoredGroupRelation.Rel C M H datum grp psi parameters r).
Theorem satisfied_group:forall c j cv nf,
  StoredConstructorReading.Entry C M H datum env c j cv(length ds)nf->cv_lparams cv=lps->
  NestedMonoMotive.Satisfied env model phi(vars++NestedPositivity.grpHoles(length vars)grp)relation.
Proof.
  intros c j cv nf stored levels a b[from[to[small[large[related[[X[Y[typed[typed'[-> ->]]]]][-> ->]]]]]]].
  destruct(satisfied from to related)as[before after].
  destruct(checked from before)as[pfrom afrom];destruct(checked to after)as[pto ato].
  split.
  - pose proof(StoredNestedContext.satisfied C M H env cval ctx datum clause signature syntax readings lookup
      vars us ds grp c j cv(length ds)nf group stored eq_refl frames phi from from X
      before ltac:(intros a ha;exact(proj1(Forall_forall _ _)afrom a ha)))as ready.
    rewrite levels in ready;apply ready;assumption.
  - pose proof(StoredNestedContext.satisfied C M H env cval ctx datum clause signature syntax readings lookup
      vars us ds grp c j cv(length ds)nf group stored eq_refl frames phi to to Y
      after ltac:(intros a ha;exact(proj1(Forall_forall _ _)ato a ha)))as ready.
    rewrite levels in ready;apply ready;assumption.
Qed.
Theorem frame:
  FlatPositivityAcc.AccHoleFrame ctx prog(length vars)(NestedHolePositions.Q ctx prog(length vars))r->
  FlatPositivityAcc.AccHoleFrame ctx(rev(NestedPositivity.grpNews us ds(length vars)grp)++prog)(length vars+length grp)
    (NestedHolePositions.Q ctx(rev(NestedPositivity.grpNews us ds(length vars)grp)++prog)(length vars+length grp))relation.
Proof.
  intros inherited;pose proof(proj1 inherited)as agree;rewrite depth in agree.
  pose proof(StoredGroupRelation.frame C M H ctx datum prog us ds grp psi parameters r agree)as ready.
  unfold StoredGroupRelation.StoredGroupRelation.news in ready;rewrite <-depth in ready;exact ready.
Qed.
End Context.
End SourceNestedGroupContext.
Print Assumptions SourceNestedGroupContext.satisfied_group.
