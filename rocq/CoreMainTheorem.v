(** Capstones for the CURRENT checker under only the primitive set laws
    and explicit classical meta-logic. These do not claim full upstream
    parser/checker coverage; they close the derived-interface assumption gap. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Frontend MainTheorem CoreBridge.
Import ListNotations.

Section CoreCapstones.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).

Theorem model_exists_from_core : forall pins ds env,
  checkDecls ModeVerified pins ds = inr env -> inhabited (@Model V (fromCore C M H) env).
Proof. exact (@model_exists V (fromCore C M H)). Qed.

Theorem no_proof_of_False_from_core : forall pins ds env c,
  checkDecls ModeVerified pins ds = inr env ->
  In c (env_consts env) -> cv_type (toConstantVal c) = EConst falseName [] -> False.
Proof. exact (@no_proof_of_False_cached V (fromCore C M H)). Qed.

Theorem no_False_declaration_from_core : forall chunks,
  jsonWithTheoremFalse chunks -> exists e, runPipeline chunks = inl e.
Proof. exact (@no_False_declaration V (fromCore C M H)). Qed.

End CoreCapstones.

Print Assumptions model_exists_from_core.
Print Assumptions no_proof_of_False_from_core.
Print Assumptions no_False_declaration_from_core.
