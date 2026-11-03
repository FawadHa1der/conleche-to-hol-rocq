(** The proved source knot supplies the actual CheckerOps services consumed
    by declaration and inductive installation. No legacy checker is called. *)
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  CoreReduction SourceClaims SourcePropExecution SourceKnot SourceDeclaration.
Unset Implicit Arguments.
Module SourceServices.
Import BlockInstallation CoreReduction.
Section Services.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (r : Calls).
Hypothesis calls : forall phi, SourceKnot.Sound env m phi r.
Theorem infer : forall phi d e T, opInfer (checkerOps r) env d e=ret T -> SourceClaims.Full env m phi d e T.
Proof. intros; exact (SourceKnot.infer_sound env m phi r (calls phi) d e T H). Qed.
Theorem sort : forall phi d e u, opEnsureSort (checkerOps r) env d e=ret u -> SourceClaims.Red env m phi d e (ESort u).
Proof.
  intros phi d e u h; apply SourcePropExecution.ensure_sort in h.
  exact (SourceKnot.whnf_sound env m phi r (calls phi) d e (ESort u) h).
Qed.
Theorem defeq : forall phi d a b, opDefEq (checkerOps r) env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Proof. intros; exact (SourceKnot.defeq_sound env m phi r (calls phi) d a b H). Qed.
Theorem checked_type : forall cv, checkConstantVal (checkerOps r) env cv=ret tt -> forall phi rho,
  WellDenoted (em_cval m) env phi rho (cv_type cv) /\
  IsTy (interp (em_cval m) env phi rho (cv_type cv)).
Proof.
  apply SourceDeclaration.closed_type_sound; [intros; eapply infer; eassumption|intros; eapply sort; eassumption].
Qed.
End Services.
End SourceServices.
Print Assumptions SourceServices.checked_type.
