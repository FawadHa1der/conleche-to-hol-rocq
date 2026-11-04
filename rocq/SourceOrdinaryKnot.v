(** Complete source checker semantics for ordinary declaration extensions
    of the basis, with the actual persistent native certificate invariants. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge ProjectionPoint Syntax Denotes Semantics
  BlockInstall CoreReduction CoreKnot CoreLiterals SourceClaims SourceKnot SourceNativeHereditaryKnot
  SourceScopes SourceCapabilities EnvironmentGrowth NatEquationInvariant NatWfInvariant
  SourceBasisEnvironment SourceBasisRestrictions SourceOrdinaryShape SourceReservedStructures SourceOrdinaryIota.
Import ListNotations.
Unset Implicit Arguments.
Module SourceOrdinaryKnot.
Import BlockInstallation CoreReduction CoreKnot.
Module BE:=SourceBasisEnvironment.
Section Knot.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable(env:Env)(m:EnvModel env).
Hypothesis growth:EnvironmentGrowth.Grows BE.env(em_cval(@BE.model V C M H))env(em_cval m).
Hypothesis shape:SourceOrdinaryShape.OnlyBasisData env.
Hypothesis scoped:SourceScopes.Scoped env.
Hypothesis structural:NatEquationInvariant.Certified env(em_cval m).
Hypothesis wf:NatWfInvariant.Certified env(em_cval m).
Lemma tables : env_tables env=[].
Proof. exact(eq_trans(SourceOrdinaryShape.growth_tables _ _ _ _ growth)BE.tables). Qed.
Theorem sound : forall phi fuel mode,verifiedChecks mode=true ->
  SourceKnot.Sound env m phi(pureKnot mode fuel).
Proof.
  intros phi fuel mode hv;apply(@SourceNativeHereditaryKnot.sound V ST(@from_core V C M H)env m phi);try assumption.
  - intro hn;eapply SourceCapabilities.nat_preserved;
      [exact(SourceCapabilities.growth_lookups _ _ _ _ growth)|reflexivity].
  - intros d sn i e te te' T hr hi he;exfalso.
    exact(SourceBasisRestrictions.no_projection_inference env tables sn i e te' T hr).
  - intros d sn i e te te' T hr hi he;exfalso.
    exact(SourceBasisRestrictions.no_projection_inference env tables sn i e te' T hr).
  - intros k md hm lower;exact(@SourceOrdinaryIota.reduction V C M H env m growth shape k md phi hm lower).
  - intros md r hm hs d sn i e e' hr;exfalso.
    exact(SourceBasisRestrictions.no_projection_reduction env tables md r d sn i e e' hr).
  - intros r hs d a b hr;exfalso.
    exact(SourceReservedStructures.no_eta env(SourceOrdinaryShape.inductives_reserved env shape)r d a b hr).
  - intros r hs d a b hr;exfalso.
    exact(SourceReservedStructures.no_unit env(SourceOrdinaryShape.inductives_reserved env shape)r d a b hr).
Qed.
End Knot.
End SourceOrdinaryKnot.
Print Assumptions SourceOrdinaryKnot.sound.
