(** Accepted Nat operation guards supply raw name support for every native
    result. This discharges the syntactic native-result condition without
    assuming arithmetic semantic laws. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall CoreLiterals CoreNative
  NatOperationChecks NatEquationInvariant NatWfInvariant SourceCertifiedNat
  SourceResolveSyntax SourceResolveLiteral SourceResolveNative.
Unset Implicit Arguments.
Module SourceResolveCapabilities.
Import BlockInstallation CoreLiterals CoreNative NatOperationChecks SourceResolveSyntax.
Theorem result:forall env c,natOpGuard env c=true->forall a b out,natOpResult c a b=Some out->R env out.
Proof.
  intros env c hg a b out hr;unfold natOpGuard in hg;apply andb_true_iff in hg as[hg hb];apply andb_true_iff in hg as[hn hd].
  assert(hbool:Name_eqb c natBeqName||Name_eqb c natBleName=true->
    resolved env boolTrueName=true /\resolved env boolFalseName=true).
  { intro hc;rewrite hc in hb;cbn[orb]in hb;apply andb_true_iff in hb as[ht hf];unfold resolved;
    destruct(Env_find env boolTrueName);[|discriminate];destruct(Env_find env boolFalseName);[split;reflexivity|discriminate]. }
  unfold natOpResult in hr;
    repeat match type of hr with context[if ?test then _ else _]=>destruct test eqn:? end;
    try discriminate;inversion hr;subst out;
    try solve[apply SourceResolveLiteral.nat_guard;exact hn].
  all: destruct(hbool eq_refl);assumption.
Qed.
Theorem installed:forall env,
  (forall c,Name_mem c binaryNames=true->natOpStored env c=true->natOpGuard env c=true)->SourceResolveNative.Installed env.
Proof. intros env hp c hc hs a b out hr;exact(result env c(hp c hc hs)a b out hr). Qed.
Section Certified.
Context{V:Type}`{ST:SetTheory V}.
Variables(env:Env)(m:EnvModel env).
Theorem certified:NatEquationInvariant.Certified env(em_cval m)->NatWfInvariant.Certified env(em_cval m)->
  SourceResolveNative.Installed env.
Proof.
  intros structural wf;apply installed;intros c hc hs.
  apply(SourceCertifiedNat.binary_partition c)in hc as[hc|hc].
  - exact(proj1(structural(fun _=>0)c hc hs)).
  - exact(proj1(NatWfInvariant.pins env(em_cval m)wf(fun _=>0)c hc hs)).
Qed.
End Certified.
End SourceResolveCapabilities.
Print Assumptions SourceResolveCapabilities.certified.
