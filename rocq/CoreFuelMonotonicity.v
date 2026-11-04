(** Increasing the actual pure checker's recursion fuel preserves every
    successful result, for all six slots and all modes. This theorem is
    operational and does not assume semantic checker soundness. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreInference CoreDefEq CoreKnot
  ResultRefinement ReductionRefinement InferenceRefinement EqualityRefinement.
Unset Implicit Arguments.
Module CoreFuelMonotonicity.
Import BlockInstallation CoreReduction CoreKnot ResultRefinement.
Local Opaque checkFuel whnfLoopFuel whnfCoreLoopFuel CoreDefEq.defeqLoopFuel CoreDefEq.lamsFuel.
Theorem all_slots:forall fuel fuel',fuel<=fuel' ->forall mode,
  CallsRefine(pureKnot mode fuel)(pureKnot mode fuel').
Proof.
  induction fuel as[|fuel ih];intros fuel' hle mode.
  - constructor;intros;apply failure.
  - destruct fuel' as[|fuel'];[lia|].
    pose proof(ih fuel' ltac:(lia)mode)as hp.
    pose proof(ih fuel' ltac:(lia)(CoreDefEq.toEager mode))as he.
    constructor;cbn[pureKnot coreKnot whnfCore whnf infer defeq defeqE inferIO].
    + intros;apply ReductionRefinement.core_body;exact hp.
    + intros;apply ReductionRefinement.normal_body;exact hp.
    + intros;apply InferenceRefinement.body;exact hp.
    + intros;apply EqualityRefinement.body;exact hp.
    + intros;apply EqualityRefinement.body;exact he.
    + intros;apply InferenceRefinement.body;apply io_view_refines;exact hp.
Qed.
Theorem infer_monotone:forall mode fuel fuel' env d e T,fuel<=fuel' ->
  infer(pureKnot mode fuel)env d e=ret T ->infer(pureKnot mode fuel')env d e=ret T.
Proof. intros;exact(full_refines _ _(all_slots fuel fuel' H mode)env d e T H0). Qed.
Theorem equality_monotone:forall mode fuel fuel' env d a b result,fuel<=fuel' ->
  defeq(pureKnot mode fuel)env d a b=ret result ->defeq(pureKnot mode fuel')env d a b=ret result.
Proof. intros;exact(equal_refines _ _(all_slots fuel fuel' H mode)env d a b result H0). Qed.
End CoreFuelMonotonicity.
Print Assumptions CoreFuelMonotonicity.all_slots.
