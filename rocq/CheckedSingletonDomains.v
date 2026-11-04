(** The executed large-Prop field checker establishes the mixed
    proof/index-recovery condition for its actual opened field telescope.
    Per-field source contexts are derived from the typed original telescope
    and preceding arguments. No field-determination premise is supplied. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc FieldInvariants SourceFrame SourceContext SourceClaims
  ParameterContextBridge SingletonFieldChecks IndexedSingletonFields OpenFieldContext.
Import ListNotations.
Unset Implicit Arguments.
Module CheckedSingletonDomains.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono SourceFrame SourceContext.
Section Checked.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cval:=(em_cval model).
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Theorem determines:forall n e dep fvs tail gamma rho idxArgs s sorts,
  openPisAtFvars n e dep=Some(fvs,tail)->ParameterContextBridge.FramedType cval env phi gamma dep e->
  Sat cval env phi gamma rho->checkStructFieldSortsI ops env true true s dep fvs idxArgs n=ret sorts->
  IndexedSingletonFields.Determines C M H cval env phi rho
    (FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))(map(readAt(dep+n))idxArgs).
Proof.
  intros n e dep fvs tail gamma rho idxArgs s sorts hopen htyped hsat hrun i hi.
  destruct(openPisAtFvars_vars _ _ _ _ _ hopen)as[hlen hvars].
  destruct(SingletonFieldChecks.fields ops env s dep fvs idxArgs n sorts hrun)as[hslen hfields].
  assert(hif:i<n)by(rewrite ConstructorFieldInvariants.readFields_length,length_map,hlen in hi;exact hi).
  assert(hui:nth_error sorts i=Some(nth i sorts LZero))by(apply nth_error_nth';lia).
  destruct(SingletonFieldChecks.field env model phi ops infer sort s dep fvs idxArgs n sorts hrun i _ hui)
    as[fv[hfv hcase]].
  assert(hdom:nth_error(map fvarTypeD fvs)i=Some(fvarTypeD fv))by(rewrite nth_error_map,hfv;reflexivity).
  pose proof(ConstructorFieldInvariants.readFields_nth _ dep _ _ hdom)as hread.
  destruct hcase as[hprop|hindex].
  - left;intros xs hfit.
    destruct(OpenFieldContext.field cval env phi n e dep fvs tail hopen gamma rho htyped hsat xs hfit i fv hfv)
      as[gamma'[hf[hc[hs hg]]]].
    rewrite(nth_error_nth _ _ (ESort LZero)hread);exact(proj2(hprop gamma' _ hf hc hs hg)).
  - right;destruct(hvars i fv hfv)as[ty he];subst fv.
    apply in_map_iff;exists(EFVar(dep+i)ty);split;[|exact hindex].
    cbn[readAt closeN];rewrite ConstructorFieldInvariants.readFields_length,length_map,hlen;f_equal;lia.
Qed.
End Checked.
End CheckedSingletonDomains.
Print Assumptions CheckedSingletonDomains.determines.
