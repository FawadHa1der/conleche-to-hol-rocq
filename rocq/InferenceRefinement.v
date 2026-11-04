(** Success refinement through full and infer-only source inference bodies. *)
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreInference ResultRefinement.
Unset Implicit Arguments.
Module InferenceRefinement.
Import BlockInstallation CoreReduction ResultRefinement.
Section Refine.
Variables p q:Calls.
Hypothesis calls:CallsRefine p q.
Theorem argument:forall env d a ta ty,Refines(CoreInference.defeqArg p env d a ta ty)(CoreInference.defeqArg q env d a ta ty).
Proof. intros;unfold CoreInference.defeqArg;steps. Qed.
#[local] Hint Resolve argument ensureSort_refines:refinement.
Theorem body:forall full env d e,Refines(CoreInference.body full p env d e)(CoreInference.body full q env d e).
Proof. intros;unfold CoreInference.body;steps. Qed.
End Refine.
End InferenceRefinement.
Print Assumptions InferenceRefinement.body.
