(** Depth-renaming for actual IO proof-irrelevance queries and proposition
    fast paths. The two type-sort chains retain the source evaluation order. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreCertificates SourceFrame SourceShift SourceShiftProp
  SourceShiftCalls CachedProofIrrelevance.
Unset Implicit Arguments.
Module SourceShiftProofIrrelevance.
Import BlockInstallation SourceFrame SourceShift SourceShiftCalls.
Section Shift.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Lemma type_sort:forall p d e,p<=d ->Frame d e ->
  CachedProofIrrelevance.typeSort r env(S d)(shift p e)=mapResult(shift p)(CachedProofIrrelevance.typeSort r env d e).
Proof.
  intros p d e hpd he;unfold CachedProofIrrelevance.typeSort.
  eapply bind_map;[apply io_shift;[exact shifts|exact hpd|exact he]|intros ta hta].
  pose proof(io_frames env r frames d e ta he hta)as hfta.
  eapply bind_map;[apply io_shift;[exact shifts|exact hpd|exact hfta]|intros tta htta].
  apply normal_shift;[exact shifts|exact hpd|exact(io_frames env r frames d ta tta hfta htta)].
Qed.
Theorem proof_irrelevance:forall p d a b,p<=d ->Frame d a ->Frame d b ->
  CoreCertificates.proofIrrel r env(S d)(shift p a)(shift p b)=CoreCertificates.proofIrrel r env d a b.
Proof.
  intros p d a b hpd ha hb;unfold CoreCertificates.proofIrrel;rewrite <-!CachedProofIrrelevance.proof_reference.
  unfold CachedProofIrrelevance.proofIrrel.
  eapply bind_same;[apply type_sort;[exact hpd|exact ha]|intros sa hsa].
  destruct sa;cbn[shift];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - apply bind_equal;intros okA hA.
    eapply bind_same;[apply type_sort;[exact hpd|exact hb]|intros sb hsb].
    destruct sb;cbn[shift];try reflexivity;destruct(p<=?n);reflexivity.
Qed.
Theorem proposition_irrelevance:forall p d a b,p<=d ->Frame d a ->Frame d b ->
  CoreCertificates.propIrrel r env(S d)(shift p a)(shift p b)=CoreCertificates.propIrrel r env d a b.
Proof.
  intros p d a b hpd ha hb;unfold CoreCertificates.propIrrel.
  destruct(SourceShiftProp.fast_queries env a p)as[hna hpa];destruct(SourceShiftProp.fast_queries env b p)as[hnb hpb].
  rewrite hna,hnb,hpa,hpb;destruct(PropRead.PropRead.notProofFast env a||PropRead.PropRead.notProofFast env b);[reflexivity|].
  destruct(PropRead.PropRead.isProofFast env a&&PropRead.PropRead.isProofFast env b);[reflexivity|apply proof_irrelevance;assumption].
Qed.
End Shift.
End SourceShiftProofIrrelevance.
Print Assumptions SourceShiftProofIrrelevance.proof_irrelevance.
Print Assumptions SourceShiftProofIrrelevance.proposition_irrelevance.
