(** All actual source equality branches and bounded delta/lambda loops
    preserve successful values under callback success refinement. *)
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreDefEq
  ResultRefinement CertificateRefinement MajorRefinement ReductionRefinement.
Unset Implicit Arguments.
Module EqualityRefinement.
Import BlockInstallation CoreReduction CoreDefEq ResultRefinement.
Local Opaque lamsFuel defeqLoopFuel whnfLoopFuel whnfCoreLoopFuel.
Section Refine.
Variables p q:Calls.
Hypothesis calls:CallsRefine p q.
#[local] Hint Resolve CertificateRefinement.equality_list CertificateRefinement.proof_irrelevance
  CertificateRefinement.proposition_irrelevance CertificateRefinement.eta CertificateRefinement.stuck
  MajorRefinement.native checker_refines ReductionRefinement.projection:refinement.
Theorem bool_shortcut:forall env d e,Refines(boolTrueShortcut p env d e)(boolTrueShortcut q env d e).
Proof. intros;unfold boolTrueShortcut;steps. Qed.
Theorem spine:forall env d a b,Refines(defeqSpine p env d a b)(defeqSpine q env d a b).
Proof. intros;unfold defeqSpine;steps. Qed.
Theorem lambda_inner:forall mode env d a b,Refines(defeqLamsInner mode p env d a b)(defeqLamsInner mode q env d a b).
Proof. intros;unfold defeqLamsInner;steps. Qed.
#[local] Hint Resolve bool_shortcut spine lambda_inner:refinement.
Theorem lambdas:forall fuel mode env d A1 B1 A2 B2,
  Refines(defeqLams mode p env fuel d A1 B1 A2 B2)(defeqLams mode q env fuel d A1 B1 A2 B2).
Proof. induction fuel;intros;cbn[defeqLams];steps. Qed.
#[local] Hint Resolve lambdas:refinement.
Theorem quick:forall mode env d a b,Refines(quickDefEq mode p env d a b)(quickDefEq mode q env d a b).
Proof. intros;unfold quickDefEq;steps. Qed.
Theorem offset:forall env d a b,Refines(defeqOffset p env d a b)(defeqOffset q env d a b).
Proof. intros;unfold defeqOffset;steps. Qed.
Theorem unfold_projection:forall env d e,Refines(tryUnfoldProjApp p env d e)(tryUnfoldProjApp q env d e).
Proof. intros;unfold tryUnfoldProjApp;steps. Qed.
#[local] Hint Resolve quick offset unfold_projection:refinement.
Theorem delta_quick:forall mode env d a b,Refines(deltaQuick mode p env d a b)(deltaQuick mode q env d a b).
Proof. intros;unfold deltaQuick;steps. Qed.
#[local] Hint Resolve delta_quick:refinement.
Theorem delta_left:forall mode env d a b,Refines(deltaLeft mode p env d a b)(deltaLeft mode q env d a b).
Proof. intros;unfold deltaLeft;steps. Qed.
Theorem delta_right:forall mode env d a b,Refines(deltaRight mode p env d a b)(deltaRight mode q env d a b).
Proof. intros;unfold deltaRight;steps. Qed.
Theorem delta_both:forall mode env d a b,Refines(deltaBoth mode p env d a b)(deltaBoth mode q env d a b).
Proof. intros;unfold deltaBoth;steps. Qed.
#[local] Hint Resolve delta_left delta_right delta_both:refinement.
Theorem delta_step:forall mode env d a b,Refines(lazyDeltaStep mode p env d a b)(lazyDeltaStep mode q env d a b).
Proof. intros;unfold lazyDeltaStep;steps. Qed.
#[local] Hint Resolve delta_step:refinement.
Theorem delta_loop:forall fuel mode env d a b,
  Refines(lazyDeltaReduction mode p env d fuel a b)(lazyDeltaReduction mode q env d fuel a b).
Proof. induction fuel;intros;cbn[lazyDeltaReduction];steps. Qed.
Theorem delta_projection:forall fuel mode env d sn i a b,
  Refines(lazyDeltaProjReduction mode p env d sn i fuel a b)(lazyDeltaProjReduction mode q env d sn i fuel a b).
Proof. induction fuel;intros;cbn[lazyDeltaProjReduction];steps. Qed.
#[local] Hint Resolve delta_loop delta_projection:refinement.
Theorem projection_pair:forall mode env d a b,Refines(defeqProjPair mode p env d a b)(defeqProjPair mode q env d a b).
Proof. intros;unfold defeqProjPair;steps. Qed.
Theorem stuck:forall mode env d a b,Refines(defeqStuck mode p env d a b)(defeqStuck mode q env d a b).
Proof. intros;unfold defeqStuck;steps. Qed.
#[local] Hint Resolve projection_pair stuck:refinement.
Theorem body:forall mode env d a b,Refines(defeqBody mode p env d a b)(defeqBody mode q env d a b).
Proof. intros;unfold defeqBody;steps. Qed.
End Refine.
End EqualityRefinement.
Print Assumptions EqualityRefinement.body.
