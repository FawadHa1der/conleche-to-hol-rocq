(** Checked major fabrication commutes with depth renaming. Its successful
    outputs retain frames using the actual scope/annotation-leaf guard. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall MajorPreparation CoreReduction CoreCertificates SourceFrame SourceScopeAllowed
  SourceShift SourceShiftCalls SourceShiftGuards SourceShiftProofIrrelevance.
Unset Implicit Arguments.
Module SourceShiftFabrication.
Import BlockInstallation SourceFrame SourceShift SourceShiftCalls.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Theorem checked:forall mode p d tm major fab,p<=d ->Frame d tm ->Frame d major ->Frame d fab ->
  MajorPreparation.checkedFabrication mode(CoreReduction.majorCalls r)env(S d)(shift p tm)(shift p major)(shift p fab)=
  mapResult(shift p)(MajorPreparation.checkedFabrication mode(CoreReduction.majorCalls r)env d tm major fab).
Proof.
  intros mode p d tm major fab hpd ht hm hf;unfold MajorPreparation.checkedFabrication.
  rewrite(SourceShiftGuards.scope_allowed d p fab major hpd(proj1 hf)(proj1 hm));destruct(MajorPreparation.scopeAllowed d fab major);[|reflexivity].
  cbn[CoreReduction.majorCalls MajorPreparation.inferOnly MajorPreparation.fullOps CoreReduction.checkerOps opDefEq].
  eapply bind_map;[apply io_shift;[exact shifts|exact hpd|exact hf]|intros tfab htf].
  rewrite(equal_shift env r shifts p d tm tfab hpd ht(io_frames env r frames d fab tfab hf htf)).
  destruct(CoreReduction.defeq r env d tm tfab)as[err|ok];[reflexivity|];cbn[bind ret];destruct ok;[|reflexivity].
  assert(hcert:(if verifiedChecks mode then MajorPreparation.proofIrrel(CoreReduction.majorCalls r)env(S d)(shift p fab)(shift p major)else ret true)=
    (if verifiedChecks mode then MajorPreparation.proofIrrel(CoreReduction.majorCalls r)env d fab major else ret true)).
  { destruct(verifiedChecks mode);[apply SourceShiftProofIrrelevance.proof_irrelevance;assumption|reflexivity]. }
  rewrite hcert;destruct(if verifiedChecks mode then MajorPreparation.proofIrrel(CoreReduction.majorCalls r)env d fab major else ret true)as[err|yes];[reflexivity|destruct yes;reflexivity].
Qed.
Theorem result_frame:forall mode d tm major fab v,Frame d major ->
  MajorPreparation.checkedFabrication mode(CoreReduction.majorCalls r)env d tm major fab=ret v ->Frame d v.
Proof.
  intros mode d tm major fab v hm hr;unfold MajorPreparation.checkedFabrication in hr;
    destruct(MajorPreparation.scopeAllowed d fab major)eqn:hs;[|inversion hr;subst;exact hm].
  pose proof(proj1(SourceScopeAllowed.frame d fab major hs hm))as hf.
  apply bind_ok in hr as[tfab[htf hr]];apply bind_ok in hr as[ok[hok hr]];destruct ok;[|inversion hr;subst;exact hm].
  apply bind_ok in hr as[yes[hy hr]];destruct yes;inversion hr;subst;assumption.
Qed.
End Simulation.
End SourceShiftFabrication.
Print Assumptions SourceShiftFabrication.checked.
Print Assumptions SourceShiftFabrication.result_frame.
