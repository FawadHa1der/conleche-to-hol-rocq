(** Complete raw major-to-constructor conversion under depth renaming,
    retaining source K/eta/And branch priority and normalized IO types. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall IotaExecution MajorPreparation CoreReduction SourceFrame
  SourceShift SourceShiftCalls SourceShiftReduction SourceShiftMajorBranches CachedMajorTypes CachedMajorBranches CachedMajorConversion.
Import ListNotations.
Unset Implicit Arguments.
Module SourceShiftMajorConversion.
Import BlockInstallation SourceFrame SourceShift SourceShiftCalls CachedMajorBranches IotaExecution.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Lemma type_shift:forall p d major,p<=d ->Frame d major ->
  CachedMajorTypes.typePure r env(S d)(shift p major)=mapResult(shift p)(CachedMajorTypes.typePure r env d major).
Proof.
  intros p d major hpd hm;unfold CachedMajorTypes.typePure.
  eapply bind_map;[apply io_shift;[exact shifts|exact hpd|exact hm]|intros tm htm].
  apply normal_shift;[exact shifts|exact hpd|eapply io_frames;[exact frames|exact hm|exact htm]].
Qed.
Lemma type_frame:forall d major tm,Frame d major ->CachedMajorTypes.typePure r env d major=ret tm ->Frame d tm.
Proof.
  intros d major tm hm hr;unfold CachedMajorTypes.typePure in hr;apply bind_ok in hr as[t[ht hr]].
  eapply normal_frames;[exact frames|eapply io_frames;[exact frames|exact hm|exact ht]|exact hr].
Qed.
Lemma typed:forall mode p d branch rl cvj cnP T cvT caps major,p<=d ->Frame d major ->
  CachedMajorConversion.typed mode r env(S d)branch rl cvj cnP T cvT caps(shift p major)=
  mapResult(shift p)(CachedMajorConversion.typed mode r env d branch rl cvj cnP T cvT caps major).
Proof.
  intros mode p d branch rl cvj cnP T cvT caps major hpd hm;unfold CachedMajorConversion.typed.
  eapply bind_map;[apply type_shift;assumption|intros tm htm].
  apply SourceShiftMajorBranches.branch;[exact shifts|exact frames|exact hpd|exact hm|eapply type_frame;[exact hm|exact htm]].
Qed.
Lemma typed_frame:forall mode d branch rl cvj cnP T cvT caps major v,Frame d major ->
  CachedMajorConversion.typed mode r env d branch rl cvj cnP T cvT caps major=ret v ->Frame d v.
Proof.
  intros mode d branch rl cvj cnP T cvT caps major v hm hr;unfold CachedMajorConversion.typed in hr;apply bind_ok in hr as[tm[htm hr]].
  eapply SourceShiftMajorBranches.branch_frame;[exact hm|exact hr].
Qed.
Theorem conversion:forall mode p d recName rules major,p<=d ->Frame d major ->
  MajorPreparation.majorToCtor mode(CoreReduction.majorCalls r)env(S d)recName rules(shift p major)=
  mapResult(shift p)(MajorPreparation.majorToCtor mode(CoreReduction.majorCalls r)env d recName rules major).
Proof.
  intros mode p d recName rules major hpd hm;rewrite <-!CachedMajorConversion.pure_reference;unfold CachedMajorConversion.pure.
  rewrite SourceShiftReduction.constructor;destruct(MajorPreparation.isCtorApp env major);[reflexivity|].
  destruct rules as[|rl[|rl' rest]];try reflexivity.
  destruct(Env_find env(rr_ctor rl))as[ci|];[destruct ci|];try reflexivity.
  destruct(getAppFn(piResult(cv_type val)));try reflexivity.
  destruct(Env_find env n)as[ci|];[destruct ci|];try reflexivity.
  destruct(rr_k rl);[apply typed;assumption|];destruct(rr_eta rl);[apply typed;assumption|].
  destruct(Name_eqb n MajorPreparation.andName);[apply typed;assumption|reflexivity].
Qed.
Theorem conversion_frame:forall mode d recName rules major v,Frame d major ->
  MajorPreparation.majorToCtor mode(CoreReduction.majorCalls r)env d recName rules major=ret v ->Frame d v.
Proof.
  intros mode d recName rules major v hm hr;rewrite <-CachedMajorConversion.pure_reference in hr;unfold CachedMajorConversion.pure in hr.
  destruct(MajorPreparation.isCtorApp env major);[inversion hr;subst;exact hm|].
  destruct rules as[|rl[|rl' rest]];try solve[inversion hr;subst;exact hm].
  destruct(Env_find env(rr_ctor rl))as[ci|];[destruct ci|];try solve[inversion hr;subst;exact hm].
  destruct(getAppFn(piResult(cv_type val)));try solve[inversion hr;subst;exact hm].
  destruct(Env_find env n)as[ci|];[destruct ci|];try solve[inversion hr;subst;exact hm].
  destruct(rr_k rl);[eapply typed_frame;[exact hm|exact hr]|];destruct(rr_eta rl);[eapply typed_frame;[exact hm|exact hr]|].
  destruct(Name_eqb n MajorPreparation.andName);[eapply typed_frame;[exact hm|exact hr]|inversion hr;subst;exact hm].
Qed.
End Simulation.
End SourceShiftMajorConversion.
Print Assumptions SourceShiftMajorConversion.conversion.
Print Assumptions SourceShiftMajorConversion.conversion_frame.
