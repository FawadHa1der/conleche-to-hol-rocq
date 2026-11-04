(** Full iota certificates, canonical indices and nested stored pins commute
    with source depth renaming; substitution-generated query frames are derived. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall IotaExecution CoreReduction SourceFrame SourceReduction
  SourceShift SourceShiftCalls SourceShiftReduction SourceShiftLists CachedIotaLists.
Import ListNotations.
Unset Implicit Arguments.
Module SourceShiftIotaLists.
Import BlockInstallation SourceFrame SourceShift SourceShiftCalls.
Section Simulation.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis shifts:Shift env r.
Hypothesis frames:Frames env r.
Theorem certificates:forall xs p d ty,p<=d ->Frame d ty ->Forall(Frame d)xs ->
  IotaExecution.iotaCertsFull(CoreReduction.checkerOps r)env(S d)(shift p ty)(map(shift p)xs)=
  IotaExecution.iotaCertsFull(CoreReduction.checkerOps r)env d ty xs.
Proof.
  induction xs as[|x xs ih];intros p d ty hpd ht hxs;[reflexivity|].
  inversion hxs as[|x0 xs0 hx htail];subst;destruct ty;cbn[shift map IotaExecution.iotaCertsFull];try reflexivity.
  - destruct(p<=?n);reflexivity.
  - apply SourceReduction.frame_pi in ht as[hdom[hbody[hbound hleaves]]].
    cbn[CoreReduction.checkerOps opInfer opDefEq].
    eapply bind_same;[apply full_shift;[exact shifts|exact hpd|exact hx]|intros tx htx].
    rewrite(equal_shift env r shifts p d tx ty1 hpd(full_frames env r frames d x tx hx htx)hdom).
    apply bind_equal;intros eq heq;destruct eq;[|reflexivity].
    rewrite <-SourceShift.instantiate;apply ih;[exact hpd|apply frame_instantiate;assumption|exact htail].
Qed.
Theorem indices:forall p d mI rP cnP ty xs idx,p<=d ->Frame d ty ->Forall(Frame d)xs ->Forall(Frame d)idx ->
  IotaExecution.iotaIndexOk(CoreReduction.checkerOps r)env(S d)mI rP cnP(shift p ty)(map(shift p)xs)(map(shift p)idx)=
  IotaExecution.iotaIndexOk(CoreReduction.checkerOps r)env d mI rP cnP ty xs idx.
Proof.
  intros p d mI rP cnP ty xs idx hpd ht hx hi;unfold IotaExecution.iotaIndexOk;destruct(mI=?rP);[reflexivity|].
  rewrite SourceShiftReduction.residual;destruct(IotaExecution.piResidual ty xs)as[residual|]eqn:hr;[|reflexivity];cbn[option_map].
  rewrite SourceShift.args,skipn_map;apply SourceShiftLists.comparison;[exact shifts|exact hpd| |exact hi].
  apply SourceShiftLists.skip_frames,SourceShiftLists.args_frame;eapply CachedIotaLists.residual_frame;[exact ht|exact hx|exact hr].
Qed.
End Simulation.
Theorem comparands:forall rl lps us cvjLps xs rP p,
  (forall lvls pins,rr_fire rl=FireNested lvls pins ->Forall(fun pin=>hasFvar pin=false)pins) ->
  IotaExecution.recFireComparands rl lps us cvjLps(map(shift p)xs)rP=
    (fst(IotaExecution.recFireComparands rl lps us cvjLps xs rP),map(shift p)(snd(IotaExecution.recFireComparands rl lps us cvjLps xs rP))).
Proof.
  intros rl lps us cvjLps xs rP p hp;unfold IotaExecution.recFireComparands;destruct(rr_fire rl)as[|lvls pins]eqn:hfire;cbn[fst snd].
  - rewrite firstn_map;reflexivity.
  - rewrite firstn_map,map_map;f_equal;apply map_ext_in;intros pin hin.
    rewrite SourceShiftReduction.spine,SourceShift.levels.
    rewrite SourceShift.closed_self;[reflexivity|exact(proj1(Forall_forall _ _)(hp lvls pins eq_refl)pin hin)].
Qed.
End SourceShiftIotaLists.
Print Assumptions SourceShiftIotaLists.certificates.
Print Assumptions SourceShiftIotaLists.indices.
Print Assumptions SourceShiftIotaLists.comparands.
