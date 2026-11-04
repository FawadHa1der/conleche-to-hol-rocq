(** Actual K/eta/And rescue branches commute with depth renaming. Fabricated
    arguments are framed structurally from the normalized type and major. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall IotaExecution MajorPreparation CoreReduction SourceFrame SourceConstants SourceSpines SourceScopeAllowed
  SourceShift SourceShiftCalls SourceShiftGuards SourceShiftLists SourceShiftFabrication CachedMajorBranches.
Import ListNotations.
Unset Implicit Arguments.
Module SourceShiftMajorBranches.
Import BlockInstallation SourceFrame SourceShift SourceShiftCalls CachedMajorBranches.
Lemma app_shift:forall c us p xs,mkAppN(EConst c us)(map(shift p)xs)=shift p(mkAppN(EConst c us)xs).
Proof. intros;rewrite SourceShift.apps;reflexivity. Qed.
Lemma app_frame:forall d c us xs,Forall(Frame d)xs ->Frame d(mkAppN(EConst c us)xs).
Proof. intros;apply SourceSpines.frame;split;[apply SourceConstants.closed_frame;reflexivity|assumption]. Qed.
Lemma eta_args:forall T xs major n p,
  MajorPreparation.etaFabArgs T(map(shift p)xs)(shift p major)n=map(shift p)(MajorPreparation.etaFabArgs T xs major n).
Proof. intros;unfold MajorPreparation.etaFabArgs;rewrite SourceShiftLists.projections,map_app;reflexivity. Qed.
Lemma eta_frames:forall d T xs major n,Forall(Frame d)xs ->Frame d major ->Forall(Frame d)(MajorPreparation.etaFabArgs T xs major n).
Proof. intros;unfold MajorPreparation.etaFabArgs;apply Forall_app;split;[assumption|apply SourceShiftLists.projection_frames;assumption]. Qed.
Lemma and_args:forall T xs major p,
  map(shift p)xs++[EProj T 0(shift p major);EProj T 1(shift p major)]=
  map(shift p)(xs++[EProj T 0 major;EProj T 1 major]).
Proof. intros;rewrite map_app;reflexivity. Qed.
Lemma and_frames:forall d T xs major,Forall(Frame d)xs ->Frame d major ->Forall(Frame d)(xs++[EProj T 0 major;EProj T 1 major]).
Proof. intros;apply Forall_app;split;[assumption|constructor;[exact H0|constructor;[exact H0|constructor]]]. Qed.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Theorem branch:forall mode branch rl cvj cnP T cvT caps p d major tm,p<=d ->Frame d major ->Frame d tm ->
  after mode r env(S d)branch rl cvj cnP T cvT caps(shift p major)(shift p tm)=
  mapResult(shift p)(after mode r env d branch rl cvj cnP T cvT caps major tm).
Proof.
  intros mode branch rl cvj cnP T cvT caps p d major tm hpd hm ht;unfold after;rewrite SourceShift.head.
  destruct(getAppFn tm);cbn[shift];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - rewrite SourceShift.args;destruct branch.
    + destruct(Name_eqb n T&&(length(cv_lparams cvj)=?length l));[|reflexivity].
      rewrite length_map;destruct(cnP<=?length(getAppArgs tm));[|reflexivity].
      rewrite firstn_map,app_shift;apply SourceShiftFabrication.checked;[exact shifts|exact frames|exact hpd|exact ht|exact hm|].
      apply app_frame,SourceShiftLists.first_frames,SourceShiftLists.args_frame;exact ht.
    + rewrite length_map;destruct(Name_eqb n T&&(length(getAppArgs tm)=?caps_etaParams caps)&&
        (length l=?length(cv_lparams cvT))&&IotaExecution.capsNeverZero(cv_lparams cvT)l caps&&
        negb(Name_mem T reservedBasisNames)&&negb(Name_mem(caps_etaCtor caps)reservedBasisNames)&&
        MajorPreparation.towerSlotsAll env T(caps_etaFields caps));[|reflexivity].
      rewrite eta_args,app_shift.
      assert(hfab:Frame d(mkAppN(EConst(caps_etaCtor caps)l)(MajorPreparation.etaFabArgs T(getAppArgs tm)major(caps_etaFields caps)))).
      { apply app_frame,eta_frames;[apply SourceShiftLists.args_frame;exact ht|exact hm]. }
      rewrite(SourceShiftGuards.scope_allowed d p _ major hpd(proj1 hfab)(proj1 hm)).
      destruct(MajorPreparation.scopeAllowed d _ major);reflexivity.
    + rewrite length_map;destruct(Name_eqb n T&&(length(getAppArgs tm)=?cnP)&&
        (length(cv_lparams cvj)=?length l)&&MajorPreparation.andRescueSlots env(rr_ctor rl)cnP l);[|reflexivity].
      rewrite and_args,app_shift;apply SourceShiftFabrication.checked;[exact shifts|exact frames|exact hpd|exact ht|exact hm|].
      apply app_frame,and_frames;[apply SourceShiftLists.args_frame;exact ht|exact hm].
Qed.
Theorem branch_frame:forall mode branch rl cvj cnP T cvT caps d major tm v,Frame d major ->
  after mode r env d branch rl cvj cnP T cvT caps major tm=ret v ->Frame d v.
Proof.
  intros mode branch rl cvj cnP T cvT caps d major tm v hm hr;unfold after in hr.
  destruct(getAppFn tm);try solve[inversion hr;subst;exact hm].
  destruct branch;repeat match goal with hr:context[if ?b then _ else _]|-_=>destruct b eqn:? end;
    try solve[inversion hr;subst;exact hm];
    try solve[eapply SourceShiftFabrication.result_frame;[exact hm|exact hr]].
  inversion hr;subst;eapply SourceScopeAllowed.frame;[eassumption|exact hm].
Qed.
End Simulation.
End SourceShiftMajorBranches.
Print Assumptions SourceShiftMajorBranches.branch.
Print Assumptions SourceShiftMajorBranches.branch_frame.
