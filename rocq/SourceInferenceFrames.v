(** Both actual inference grades preserve hereditary source frames. This
    is syntactic and independent of semantic typing or a set-theoretic model. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreInference SourceFrame SourceReduction SourceScopes SourceConstants
  SourceShiftCalls SourceProjectionFrames CachedStoredFrames.
Unset Implicit Arguments.
Module SourceInferenceFrames.
Import BlockInstallation SourceFrame SourceShiftCalls.
Section Frames.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis frames:SourceShiftCalls.Frames env r.
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis projections:SourceProjectionFrames.Scoped env.
Theorem body:forall full d e T,Frame d e ->CoreInference.body full r env d e=ret T ->Frame d T.
Proof.
  intros full d e T he hr;destruct e;cbn[CoreInference.body]in hr.
  - discriminate.
  - pose proof(proj1(frame_fvar_type d n e he))as ht;destruct(n<?d);[inversion hr;subst;exact ht|discriminate].
  - inversion hr;subst;apply SourceConstants.closed_frame;reflexivity.
  - destruct(Env_find env n)as[ci|]eqn:hfind;[|discriminate].
    apply bind_ok in hr as[u[hu hr]];inversion hr;subst;exact(CachedStoredFrames.stored_type env scopes n ci hfind d l).
  - apply SourceReduction.frame_app in he as[hf ha];apply bind_ok in hr as[tf[htf hr]];apply bind_ok in hr as[w[hw hr]].
    pose proof(full_frames env r frames d e1 tf hf htf)as hftf.
    pose proof(normal_frames env r frames d tf w hftf hw)as hfw;destruct w;try discriminate.
    apply SourceReduction.frame_pi in hfw as[hA[hB[hbound hleaves]]];apply bind_ok in hr as[u[hu hr]];inversion hr;subst.
    apply frame_instantiate;assumption.
  - apply SourceReduction.frame_lam in he as[hA[hB[hbound hleaves]]];apply bind_ok in hr as[u[hu hr]];apply bind_ok in hr as[bt[hbt hr]];inversion hr;subst.
    apply frame_inferred_pi;[exact hA|].
    eapply full_frames;[exact frames| |exact hbt];apply frame_open;assumption.
  - apply bind_ok in hr as[tyType[hty hr]];apply bind_ok in hr as[u[hu hr]];apply bind_ok in hr as[bt[hbt hr]];apply bind_ok in hr as[v[hv hr]].
    inversion hr;subst;apply SourceConstants.closed_frame;reflexivity.
  - apply SourceReduction.frame_let in he as[hA[hv[hB[hbound hleaves]]]];apply bind_ok in hr as[u[hu hr]].
    eapply full_frames;[exact frames| |exact hr];apply frame_instantiate;assumption.
  - destruct l;cbn[CoreInference.body]in hr;
      [destruct(CoreLiterals.CoreLiterals.natLitSupported env)|destruct(CoreLiterals.CoreLiterals.strLitSupported env)];try discriminate;
      inversion hr;subst;apply SourceConstants.closed_frame;reflexivity.
  - change(Frame d e)in he;apply bind_ok in hr as[te[hte hr]];apply bind_ok in hr as[te'[hte' hr]].
    eapply SourceProjectionFrames.projection;[exact projections|exact he| |exact hr].
    eapply normal_frames;[exact frames|eapply full_frames;[exact frames|exact he|exact hte]|exact hte'].
Qed.
End Frames.
End SourceInferenceFrames.
Print Assumptions SourceInferenceFrames.body.
