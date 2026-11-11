(** Canonical abstraction preserves the raw constructor's name support.
    Its placeholders and replacement holes introduce no constant names. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity CrestNameSupport.
Import ListNotations.
Unset Implicit Arguments.
Module CanonicalCrestSupport.
Import BlockInstallation BlockPositivity.
Theorem resolved:forall env names levels np ty crest,
  constsResolve env ty=true->nestCanonCrest names levels np ty=Some crest->constsResolve env crest=true.
Proof.
  intros env names levels np ty crest supported run;unfold nestCanonCrest in run.
  destruct(instPisWith(nestPhs np)ty)as[tail|]eqn:opened;try discriminate;inversion run;subst crest.
  apply CrestNameSupport.replaceApps_support;[apply CrestNameSupport.canonSub|].
  eapply CrestNameSupport.instPis;[exact opened|exact supported|].
  unfold nestPhs;apply forallb_forall;intros e member;apply in_map_iff in member as[i[<- inside]];reflexivity.
Qed.
End CanonicalCrestSupport.
Print Assumptions CanonicalCrestSupport.resolved.
