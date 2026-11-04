(** Complete source checker semantics for partially installed basis packages
    interleaved with ordinary declarations, with the actual persistent native certificate invariants. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge ProjectionPoint Syntax Denotes Semantics BasisSyntax
  BlockInstall CoreReduction CoreKnot CoreLiterals SourceClaims SourceKnot SourceNativeHereditaryKnot
  SourceScopes SourceCapabilities EnvironmentGrowth NatEquationInvariant NatWfInvariant
  SourceBasisEnvironment SourceBasisStage SourceBasisFacts SourceBasisRestrictions SourceOrdinaryShape SourceReservedStructures SourcePartialIota.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePartialKnot.
Import BlockInstallation CoreReduction CoreKnot CoreLiterals.
Module BE:=SourceBasisEnvironment.
Section Knot.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable(env:Env)(m:EnvModel env).
Hypothesis whole:SourceBasisFacts.Whole env.
Hypothesis quot_eq:SourceBasisFacts.Loaded env BasisQuot ->SourceBasisFacts.Loaded env BasisEq.
Hypothesis agreement:forall c ci,Env_find env c=Some ci ->Env_find BE.env c=Some ci ->forall phi,
  em_cval m c phi=em_cval(@BE.model V C M H)c phi.
Hypothesis tables:env_tables env=[].
Hypothesis shape:SourceOrdinaryShape.OnlyBasisData env.
Hypothesis scoped:SourceScopes.Scoped env.
Hypothesis structural:NatEquationInvariant.Certified env(em_cval m).
Hypothesis wf:NatWfInvariant.Certified env(em_cval m).
Lemma nat_capability : natLit_wf env ->natLitSupported env=true.
Proof.
  intros[ci0[ci1[h0 rest]]].
  assert(loaded:SourceBasisFacts.Loaded env BasisNat).
  { eapply(SourceBasisFacts.present env whole BasisNat BasisSyntax.natZeroRaw);
      [right;left;reflexivity|eexists;exact h0]. }
  assert(hnat:Env_find env natName=Some BasisSyntax.natRaw)by(apply(loaded BasisSyntax.natRaw);left;reflexivity).
  assert(hzero:Env_find env natZeroName=Some BasisSyntax.natZeroRaw)by(apply(loaded BasisSyntax.natZeroRaw);right;left;reflexivity).
  assert(hsucc:Env_find env natSuccName=Some BasisSyntax.natSuccRaw)by(apply(loaded BasisSyntax.natSuccRaw);right;right;left;reflexivity).
  unfold natLitSupported;rewrite hnat,hzero,hsucc;reflexivity.
Qed.
Theorem sound : forall phi fuel mode,verifiedChecks mode=true ->
  SourceKnot.Sound env m phi(pureKnot mode fuel).
Proof.
  intros phi fuel mode hv;apply(@SourceNativeHereditaryKnot.sound V ST(@from_core V C M H)env m phi);try assumption.
  - exact nat_capability.
  - intros d sn i e te te' T hr hi he;exfalso.
    exact(SourceBasisRestrictions.no_projection_inference env tables sn i e te' T hr).
  - intros d sn i e te te' T hr hi he;exfalso.
    exact(SourceBasisRestrictions.no_projection_inference env tables sn i e te' T hr).
  - intros k md hm lower;exact(@SourcePartialIota.reduction V C M H env m shape whole quot_eq agreement k md phi hm lower).
  - intros md r hm hs d sn i e e' hr;exfalso.
    exact(SourceBasisRestrictions.no_projection_reduction env tables md r d sn i e e' hr).
  - intros r hs d a b hr;exfalso.
    exact(SourceReservedStructures.no_eta env(SourceOrdinaryShape.inductives_reserved env shape)r d a b hr).
  - intros r hs d a b hr;exfalso.
    exact(SourceReservedStructures.no_unit env(SourceOrdinaryShape.inductives_reserved env shape)r d a b hr).
Qed.
End Knot.
End SourcePartialKnot.
Print Assumptions SourcePartialKnot.sound.
