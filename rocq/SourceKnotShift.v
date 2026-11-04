(** Close the structural frame and depth-renaming induction at the actual
    six-slot pure source knot, including eager equality and hereditary IO. *)
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreInference CoreDefEq CoreKnot SourceFrame SourceScopes
  SourceShift SourceShiftCalls SourceShiftInferenceGuards SourceShiftInference SourceShiftNormal SourceShiftEqualityBody SourceShiftCoreBody
  SourceInferenceFrames SourceProjectionFrames CachedStoredFrames CachedIotaFrames.
Unset Implicit Arguments.
Module SourceKnotShift.
Import BlockInstallation SourceFrame SourceShift SourceShiftCalls CoreReduction CoreKnot.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreDefEq.defeqLoopFuel CoreDefEq.lamsFuel CoreKnot.checkFuel.
Section Knot.
Variable env:Env.
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis rules_scope:CachedStoredFrames.RulesScope env.
Hypothesis rhs_scope:CachedIotaFrames.RhsScope env.
Hypothesis projections:SourceProjectionFrames.Scoped env.
Lemma projection_bodies:SourceShiftInferenceGuards.ProjectionBodies env.
Proof. intros n i entry h;exact(proj1(projections n i entry h)). Qed.
Theorem framed:forall fuel mode,Frames env(pureKnot mode fuel).
Proof.
  induction fuel as[|fuel ih];intro mode.
  - constructor;intros;unfold UnaryFrames;intros;discriminate.
  - pose proof(ih mode)as hf;constructor.
    + intros cheap d e v he hr;change(whnfCoreBody mode(pureKnot mode fuel)env cheap d e=ret v)in hr.
      eapply SourceShiftCoreBody.body_frame;[exact hf|exact rhs_scope|exact he|exact hr].
    + intros d e v he hr;change(whnfBody(pureKnot mode fuel)env d e=ret v)in hr.
      eapply SourceShiftNormal.body_frames;[exact hf|exact scopes|exact he|exact hr].
    + intros d e v he hr;change(CoreInference.body true(pureKnot mode fuel)env d e=ret v)in hr.
      eapply SourceInferenceFrames.body;[exact hf|exact scopes|exact projections|exact he|exact hr].
    + intros d e v he hr;change(CoreInference.body false(ioView(pureKnot mode fuel))env d e=ret v)in hr.
      eapply SourceInferenceFrames.body;[apply io_view_frames;exact hf|exact scopes|exact projections|exact he|exact hr].
Qed.
Theorem renamed:forall fuel mode,Shift env(pureKnot mode fuel).
Proof.
  induction fuel as[|fuel ih];intro mode.
  - constructor;intros;unfold UnaryShift,BinaryShift;intros;reflexivity.
  - pose proof(ih mode)as hs;pose proof(framed fuel mode)as hf;constructor.
    + intros cheap p d e hpd he;change(whnfCoreBody mode(pureKnot mode fuel)env cheap(S d)(shift p e)=mapResult(shift p)(whnfCoreBody mode(pureKnot mode fuel)env cheap d e)).
      apply SourceShiftCoreBody.body;assumption.
    + intros p d e hpd he;change(whnfBody(pureKnot mode fuel)env(S d)(shift p e)=mapResult(shift p)(whnfBody(pureKnot mode fuel)env d e)).
      apply SourceShiftNormal.body;assumption.
    + intros p d e hpd he;change(CoreInference.body true(pureKnot mode fuel)env(S d)(shift p e)=mapResult(shift p)(CoreInference.body true(pureKnot mode fuel)env d e)).
      apply SourceShiftInference.body;[exact hs|exact hf|exact scopes|exact projection_bodies|exact hpd|exact he].
    + intros p d a b hpd ha hb;change(CoreDefEq.defeqBody mode(pureKnot mode fuel)env(S d)(shift p a)(shift p b)=CoreDefEq.defeqBody mode(pureKnot mode fuel)env d a b).
      apply SourceShiftEqualityBody.body;assumption.
    + intros p d a b hpd ha hb;rewrite !eager_slot.
      apply SourceShiftEqualityBody.body;[apply ih|apply framed|exact scopes|exact hpd|exact ha|exact hb].
    + intros p d e hpd he;rewrite !hereditary_io_slot.
      apply SourceShiftInference.body;[apply io_view_shift;exact hs|apply io_view_frames;exact hf|exact scopes|exact projection_bodies|exact hpd|exact he].
Qed.
End Knot.
End SourceKnotShift.
Print Assumptions SourceKnotShift.framed.
Print Assumptions SourceKnotShift.renamed.
