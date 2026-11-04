(** Callback success refinement through native operations, literal conversion
    and the actual ordered K/structure/And major preparation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall CoreLiterals CoreNative IotaExecution
  MajorPreparation CoreReduction ResultRefinement IotaRefinement.
Unset Implicit Arguments.
Module MajorRefinement.
Import BlockInstallation ResultRefinement.
Section Ops.
Variables p q:CheckerOps.
Hypothesis ops:OpsRefines p q.
Theorem literal:forall env d e,Refines(CoreLiterals.litMajorToCtor p env d e)(CoreLiterals.litMajorToCtor q env d e).
Proof. intros;unfold CoreLiterals.litMajorToCtor;steps. Qed.
Theorem projection_literal:forall env d e,Refines(CoreLiterals.projLitToCtor p env d e)(CoreLiterals.projLitToCtor q env d e).
Proof. intros;unfold CoreLiterals.projLitToCtor;steps. Qed.
Theorem native:forall env d e,Refines(CoreNative.reduceNat p env d e)(CoreNative.reduceNat q env d e).
Proof. intros;unfold CoreNative.reduceNat;steps. Qed.
End Ops.
Record MajorRefines(p q:MajorPreparation.Calls):Prop:=mkMajorRefines{
  full_ops:OpsRefines(MajorPreparation.fullOps p)(MajorPreparation.fullOps q);
  infer_only:forall env d e,Refines(MajorPreparation.inferOnly p env d e)(MajorPreparation.inferOnly q env d e)
}.
#[local] Hint Resolve full_ops infer_only literal projection_literal native:refinement.
Section Major.
Variables p q:MajorPreparation.Calls.
Hypothesis calls:MajorRefines p q.
Theorem proof_irrelevance:forall env d a b,
  Refines(MajorPreparation.proofIrrel p env d a b)(MajorPreparation.proofIrrel q env d a b).
Proof. intros;unfold MajorPreparation.proofIrrel;steps. Qed.
#[local] Hint Resolve proof_irrelevance:refinement.
Theorem fabrication:forall mode env d tm major fab,
  Refines(MajorPreparation.checkedFabrication mode p env d tm major fab)
    (MajorPreparation.checkedFabrication mode q env d tm major fab).
Proof. intros;unfold MajorPreparation.checkedFabrication;steps. Qed.
#[local] Hint Resolve fabrication:refinement.
Theorem major_to_ctor:forall mode env d c rules e,
  Refines(MajorPreparation.majorToCtor mode p env d c rules e)(MajorPreparation.majorToCtor mode q env d c rules e).
Proof. intros;unfold MajorPreparation.majorToCtor;steps. Qed.
#[local] Hint Resolve major_to_ctor:refinement.
Theorem preparation:forall mode env d c rules e,
  Refines(MajorPreparation.prepareMajor mode p env d c rules e)(MajorPreparation.prepareMajor mode q env d c rules e).
Proof. intros;unfold MajorPreparation.prepareMajor;steps. Qed.
Theorem iota:forall mode env d e,Refines(MajorPreparation.runIota mode p env d e)(MajorPreparation.runIota mode q env d e).
Proof. intros;unfold MajorPreparation.runIota;apply IotaRefinement.recursor;[exact(full_ops _ _ calls)|intros;apply preparation]. Qed.
End Major.
Theorem major_calls:forall p q,CallsRefine p q ->MajorRefines(CoreReduction.majorCalls p)(CoreReduction.majorCalls q).
Proof.
  intros p q h;constructor;cbn[CoreReduction.majorCalls MajorPreparation.fullOps MajorPreparation.inferOnly];
    eauto using checker_refines with refinement.
Qed.
End MajorRefinement.
Print Assumptions MajorRefinement.iota.
