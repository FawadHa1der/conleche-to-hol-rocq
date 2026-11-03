(** The complete actual six-slot checker over all installed basis constants.
    Its only parameters are the primitive set foundation and metalogic; all
    operational capabilities are discharged for this concrete environment. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge ProjectionPoint Syntax Denotes Semantics
  BlockInstall CoreReduction CoreKnot CoreNative SourceClaims SourceKnot SourceHereditaryKnot
  SourceScopes SourceBasisEnvironment SourceBasisRestrictions SourceBasisIota.
Unset Implicit Arguments.
Module SourceBasisKnot.
Import BlockInstallation CoreReduction CoreKnot.
Module BE:=SourceBasisEnvironment.
Lemma native_unavailable : forall c,CoreNative.natOpStored BE.env c=false.
Proof.
  intro c;unfold CoreNative.natOpStored;destruct(Env_find BE.env c)as[ci|]eqn:hf;[|reflexivity].
  destruct ci as[cv|cv value hint|cv|cv caps|cv np nf|cv mi rp rs];try reflexivity.
  exfalso;exact(BE.no_definition c cv value hint hf).
Qed.
Section Knot.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Let m:=@BE.model V C M H.
Theorem sound : forall phi fuel mode,verifiedChecks mode=true ->
  SourceKnot.Sound BE.env m phi(pureKnot mode fuel).
Proof.
  intros phi fuel mode hv;apply(@SourceHereditaryKnot.sound V ST(@from_core V C M H)BE.env m phi).
  - exact(SourceScopes.declaration_scope BE.env BE.scoped).
  - exact(SourceScopes.definition_scope BE.env BE.scoped).
  - intros;reflexivity.
  - intros d sn i e te te' T hr hi he;exfalso.
    exact(SourceBasisRestrictions.no_projection_inference BE.env BE.tables sn i e te' T hr).
  - intros d sn i e te te' T hr hi he;exfalso.
    exact(SourceBasisRestrictions.no_projection_inference BE.env BE.tables sn i e te' T hr).
  - intros c hc hn;rewrite native_unavailable in hn;discriminate.
  - intros c hc hn;rewrite native_unavailable in hn;discriminate.
  - intros k md hm lower;exact(@SourceBasisIota.reduction V C M H k md phi hm lower).
  - intros md r hm hs d sn i e e' hr;exfalso.
    exact(SourceBasisRestrictions.no_projection_reduction BE.env BE.tables md r d sn i e e' hr).
  - intros r hs d a b hr;exfalso.
    exact(SourceBasisRestrictions.no_eta BE.env BE.all_reserved r d a b hr).
  - intros r hs d a b hr;exfalso.
    exact(SourceBasisRestrictions.no_unit BE.env BE.all_reserved r d a b hr).
  - exact hv.
Qed.
End Knot.
End SourceBasisKnot.
Print Assumptions SourceBasisKnot.sound.
