(** Actual parameter comparisons remain valid under the extra binders
    of the generated rule prefix. The comparison guards provide both
    source ranges; no equality of the two context lengths is needed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping SourceClaims
  SourceVariableBindings SourceOpenBindings ClassFormerContext ClassComparisonRun ClassComparisonSemantics
  SourceComparisonValues GeneratedIHReading FlatFieldTelescope HoleMono.
Unset Implicit Arguments.
Module ClassComparisonPrefix.
Import BlockInstallation BlockPositivity GeneratedRecursorCheck OpenTyping.
Section Prefix.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cv:=(em_cval model).
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq:forall d a b,opDefEq ops env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Lemma reading:forall base xs np e,np<=length xs->fvarRange e<=np->bvarBound e=0->
  interp cv env phi(HoleMonotonicity.consList xs base)(readAt(length xs)e)=
  interp cv env phi(HoleMonotonicity.consList(firstn np xs)base)(readAt np e).
Proof.
  intros base xs np e enough range closed.
  pose proof(GeneratedIHReading.old_read C M H cv env phi e np(conj range closed)(skipn np xs)
    (HoleMonotonicity.consList(firstn np xs)base))as equal.
  rewrite(FlatFieldTelescope.consList_append V(firstn np xs)(skipn np xs)base),
    firstn_skipn,length_skipn in equal.
  replace(np+(length xs-np))with(length xs)in equal by lia;exact equal.
Qed.
Theorem parameters:forall vars tys names lps base values xs ys,
  SourceOpenBindings.Bound vars->ClassFormerContext.Signatures env lps names tys->
  length vars<=length values->
  Sat cv env phi(SourceVariableBindings.ContextOf vars)(HoleMonotonicity.consList(firstn(length vars)values)base)->
  targetParamsDefEq ops env(length vars+length tys)
    (targetAbs names(map LParam lps)(targetHoles tys(length vars)))vars xs ys=ret true->
  Forall2 SourceComparisonValues.WeakEq
    (map(fun e=>interp cv env phi(HoleMonotonicity.consList values base)(readAt(length values)e))xs)
    (map(fun e=>interp cv env phi(HoleMonotonicity.consList values base)(readAt(length values)e))ys).
Proof.
  intros vars tys names lps base values xs ys bound signatures enough sat run.
  pose proof(ClassComparisonRun.pairs _ _ _ _ _ _ _ run)as pairs;clear run.
  induction pairs;cbn[map];[constructor|constructor;[|exact IHpairs]].
  pose proof H0 as guards;destruct guards as[ca[cb[ra[rb compared]]]].
  rewrite(reading base values(length vars)x enough ra ca),(reading base values(length vars)y enough rb cb).
  exact(ClassComparisonSemantics.pair env model phi ops infer defeq vars tys names lps
    (HoleMonotonicity.consList(firstn(length vars)values)base)bound signatures sat x y H0).
Qed.
End Prefix.
End ClassComparisonPrefix.
Print Assumptions ClassComparisonPrefix.parameters.
