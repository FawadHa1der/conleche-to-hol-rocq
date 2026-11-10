(** Exact canonical class-key guards produce hereditary argument frames. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor BlockRecCheck SourceFrame CanonicalParameterFrames.
Import ListNotations.
Unset Implicit Arguments.
Module ClassParameterFrames.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame.
Theorem key:forall np params input output,Forall(Frame np)params->length params=np->
  classKeyOf np params input=ret output->Forall(Frame np)(classArgs output).
Proof.
  intros np params input output hp hlen hr;unfold classKeyOf in hr;apply bind_ok in hr as[[][hg hr]];inversion hr;subst output.
  apply guard_ok in hg as[hg _];unfold classKeyCanon;cbn[classArgs].
  apply Forall_forall;intros e he;apply in_map_iff in he as[x[he hx]];subst e.
  pose proof(proj1(forallb_forall _ _)hg(targetCanonParams params x)ltac:(unfold classKeyCanon;cbn[classArgs];apply in_map;exact hx))as hb.
  apply andb_true_iff in hb as[hbound hrange];apply Nat.eqb_eq in hbound;apply Nat.leb_le in hrange.
  apply CanonicalParameterFrames.frame;[exact hp|rewrite hlen;exact hrange|exact hbound].
Qed.
End ClassParameterFrames.
Print Assumptions ClassParameterFrames.key.
