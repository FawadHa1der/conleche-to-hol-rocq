(** The executed component comparison equates parameter readings off
    the proof point. Its context and member-hole valuation are derived
    from the source openers and installed declarations; no caller-supplied
    term-readiness, hole-membership or substitution law is required. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  OpenSyntaxFacts OpenTyping HoleMono ParameterReading ReplacementReading SourceFrame SourceContext SourceClaims
  SourceIotaCertificates SourceComparisonValues SourceBindingContext SourceVariableBindings SourceOpenBindings
  ClassComparisonRun ClassAbstractionReading ClassComparisonBindings ClassFormerContext.
Import ListNotations.
Unset Implicit Arguments.
Module ClassComparisonSemantics.
Import BlockInstallation BlockPositivity GeneratedRecursorCheck OpenSyntaxFacts OpenTyping.
Section Comparison.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cval:=(em_cval model).
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq:forall d a b,opDefEq ops env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Variables(vars tys:list Expr)(names lps:list Name)(sigma:nat->V).
Hypothesis bound:SourceOpenBindings.Bound vars.
Hypothesis signatures:ClassFormerContext.Signatures env lps names tys.
Hypothesis sat:Sat cval env phi(SourceVariableBindings.ContextOf vars)sigma.
Let hv:=ClassFormerContext.values env model phi lps names sigma.
Let extended:=vars++targetHoles tys(length vars).
Let rho:=HoleMonotonicity.consList hv sigma.
Let depth:=length vars+length tys.
Definition comparison e:=targetAbs names(map LParam lps)(targetHoles tys(length vars))(targetCanonParams vars e).
Lemma value_count:length hv=length tys.
Proof. unfold hv,ClassFormerContext.values;rewrite length_map;exact(ClassFormerContext.lengths env lps names tys signatures). Qed.
Lemma variable_count:length extended=depth.
Proof. unfold extended,depth,targetHoles;rewrite length_app,length_map,length_seq;reflexivity. Qed.
Lemma satisfied:Sat cval env phi(SourceVariableBindings.ContextOf extended)rho.
Proof. exact(ClassFormerContext.satisfied env model phi lps names tys signatures vars sigma sat). Qed.
Theorem ready:forall e,fvarRange e<=length vars->bvarBound e=0->
  SourceIotaCertificates.Good env model phi depth(SourceVariableBindings.ContextOf extended)rho(comparison e).
Proof.
  intros e range closed.
  pose proof(ClassComparisonBindings.compared_frame vars tys names(map LParam lps)e bound
    (ClassFormerContext.closed env lps names tys signatures)range closed)as framed.
  pose proof(ClassComparisonBindings.compared_known vars tys names(map LParam lps)e bound
    (ClassFormerContext.closed env lps names tys signatures)range)as known.
  change(SourceVariableBindings.Known extended(comparison e))in known.
  change(SourceFrame.Frame depth(comparison e))in framed.
  pose proof(SourceVariableBindings.exact_bindings extended(comparison e)known)as exact_bindings.
  rewrite variable_count in exact_bindings.
  destruct(SourceBindingContext.context cval env phi depth(SourceVariableBindings.ContextOf extended)(comparison e)
    ltac:(rewrite SourceVariableBindings.context_length;exact variable_count)framed exact_bindings)as[context leaves].
  exact(conj framed(conj context(leaves rho satisfied))).
Qed.
Theorem value:forall e,fvarRange e<=length vars->bvarBound e=0->
  interp cval env phi rho(readAt depth(comparison e))=interp cval env phi sigma(readAt(length vars)e).
Proof.
  intros e range closed;unfold comparison,depth,readAt.
  rewrite(ClassAbstractionReading.under_binders cval env phi names(map LParam lps)tys(length vars)hv sigma value_count
    (ClassFormerContext.named env model phi lps names tys signatures sigma)
    (targetCanonParams vars e)0 rho(WholeApplicationReading.shiftFrame_zero rho)).
  rewrite(ClassComparisonRun.canonical_close vars
    ltac:(intros i x found;destruct(bound i x found)as[ty[equal rest]];exists ty;exact equal)e range).
  rewrite <-value_count,closeN_add by lia;rewrite interp_liftN.
  apply interp_ext;apply ParameterTelescopeReading.shiftE_consList.
Qed.
Theorem pair:forall a b,ClassComparisonRun.Pair ops env depth
  (targetAbs names(map LParam lps)(targetHoles tys(length vars)))vars a b->
  SourceComparisonValues.WeakEq(interp cval env phi sigma(readAt(length vars)a))
    (interp cval env phi sigma(readAt(length vars)b)).
Proof.
  intros a b[ca[cb[ra[rb compared]]]].
  rewrite <-(value a ra ca),<-(value b rb cb).
  destruct compared as[equal|[ta[tb[ia[ib eq]]]]].
  - change(comparison a=comparison b)in equal;rewrite equal;intros _ _;reflexivity.
  - destruct(ready a ra ca)as[fa[contexta leavesa]],(ready b rb cb)as[fb[contextb leavesb]].
    destruct(proj2(proj2(infer _ _ _ ia fa))_ _ contexta satisfied leavesa)as[wa rest].
    destruct(proj2(proj2(infer _ _ _ ib fb))_ _ contextb satisfied leavesb)as[wb rest'].
    exact(defeq _ _ _ eq _ _ fa fb contexta contextb satisfied leavesa leavesb wa wb).
Qed.
Theorem parameters:forall xs ys,targetParamsDefEq ops env depth
  (targetAbs names(map LParam lps)(targetHoles tys(length vars)))vars xs ys=ret true->
  Forall2 SourceComparisonValues.WeakEq
    (map(fun e=>interp cval env phi sigma(readAt(length vars)e))xs)
    (map(fun e=>interp cval env phi sigma(readAt(length vars)e))ys).
Proof.
  intros xs ys run;pose proof(ClassComparisonRun.pairs _ _ _ _ _ _ _ run)as pairs.
  clear run;induction pairs;cbn[map];[constructor|constructor;[exact(pair x y H)|exact IHpairs]].
Qed.
End Comparison.
End ClassComparisonSemantics.
Print Assumptions ClassComparisonSemantics.parameters.
