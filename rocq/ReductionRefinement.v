(** Every actual normalization body preserves successful results when its
    recursive checker callbacks are success-refined. Internal loop fuel is
    unchanged; this lemma is uniform in that fuel. *)
From ConLeche Require Import Syntax BlockInstall CoreLiterals CoreNative MajorPreparation CoreReduction
  ResultRefinement MajorRefinement.
Unset Implicit Arguments.
Module ReductionRefinement.
Import BlockInstallation CoreReduction ResultRefinement.
Local Opaque whnfLoopFuel whnfCoreLoopFuel.
Section Refine.
Variables p q:Calls.
Hypothesis calls:CallsRefine p q.
#[local] Hint Resolve checker_refines MajorRefinement.major_calls MajorRefinement.iota
  MajorRefinement.native MajorRefinement.projection_literal:refinement.
Theorem projection:forall mode env d sn i e,
  Refines(reduceProjCore mode p env d sn i e)(reduceProjCore mode q env d sn i e).
Proof. intros;unfold reduceProjCore;steps. Qed.
#[local] Hint Resolve projection:refinement.
Theorem core_body:forall mode env cheap d e,
  Refines(whnfCoreBody mode p env cheap d e)(whnfCoreBody mode q env cheap d e).
Proof. intros;unfold whnfCoreBody;steps. Qed.
Theorem normal_step:forall env d k k',(forall e,Refines(k e)(k' e)) ->forall e,
  Refines(whnfStep p env d k e)(whnfStep q env d k' e).
Proof. intros;unfold whnfStep;steps. Qed.
Theorem normal_loop:forall fuel env d e,Refines(whnfLoop p env d fuel e)(whnfLoop q env d fuel e).
Proof. induction fuel;intros;cbn[whnfLoop];[apply reflexive|apply normal_step;intros;apply IHfuel]. Qed.
Theorem normal_body:forall env d e,Refines(whnfBody p env d e)(whnfBody q env d e).
Proof. intros;apply normal_loop. Qed.
End Refine.
End ReductionRefinement.
Print Assumptions ReductionRefinement.core_body.
Print Assumptions ReductionRefinement.normal_body.
