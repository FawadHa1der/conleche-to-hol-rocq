(** Scoped open constructor telescopes give finite bounds on their actual
    closed field and result-index readings. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockPositivity OpenTyping FlatPosMono
  SourceFrame FlatTeleAcc U4Slots BoundedTelescopeFrames.
Import ListNotations.
Unset Implicit Arguments.
Module BoundedReadFields.
Lemma reading:forall dep e,FlatPositivityMono.Scoped dep e->
  looseBVarsBounded dep(OpenTyping.readAt dep e)=true.
Proof.
  intros dep e[hf hb];apply SourceFrame.bounded_spec.
  exact(BoundedTelescopeFrames.close_bound e dep 0 ltac:(lia)hf).
Qed.
Theorem fields:forall fs dep,ConstructorU4Slots.FieldsScoped dep fs->
  BoundedTelescopeFrames.Bounded dep(FlatTelescopeAccessibility.readFields dep fs).
Proof.
  induction fs;intros dep hs;[exact I|].
  split;[apply reading;exact(proj1 hs)|apply IHfs;exact(proj2 hs)].
Qed.
Theorem results:forall dep e,FlatPositivityMono.Scoped dep e->forall a,
  In a(map(OpenTyping.readAt dep)(getAppArgs e))->looseBVarsBounded dep a=true.
Proof.
  intros dep e hs a ha;apply in_map_iff in ha as[arg[<- hin]].
  apply reading;pose proof(FlatPositivityMono.appArgs_scoped e dep hs)as args.
  rewrite Forall_forall in args;exact(args arg hin).
Qed.
End BoundedReadFields.
Print Assumptions BoundedReadFields.results.
