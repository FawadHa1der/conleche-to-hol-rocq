(** Own and outside class majors retain the actual framed argument spine. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck SourceFrame CachedFireCheck.
Import ListNotations.
Unset Implicit Arguments.
Module ClassMajorFrames.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame.
Theorem arguments:forall env p ctors pfvs fvs mty m,
  Forall(Frame(InductiveBlocks.bs_nP p))fvs->Forall(Frame(InductiveBlocks.bs_nP p))(getAppArgs mty)->
  targetMajorOf env p ctors pfvs fvs mty=ret m->Forall(Frame(InductiveBlocks.bs_nP p))(majorArgs m).
Proof.
  intros env p ctors pfvs fvs mty m hf ha hr;unfold targetMajorOf in hr;destruct(getAppFn mty);try discriminate.
  destruct(InductiveBlocks.findNameIdx _ _).
  - repeat match type of hr with bind _ _=ret _=>let v:=fresh "v" in let h:=fresh "h" in apply bind_ok in hr as[v[h hr]] end.
    inversion hr;subst m;cbn[majorArgs];apply CachedFireCheck.take_frames;exact hf.
  - repeat match type of hr with bind _ _=ret _=>let v:=fresh "v" in let h:=fresh "h" in apply bind_ok in hr as[v[h hr]] end.
    inversion hr;subst m;cbn[majorArgs];apply CachedFireCheck.take_frames;exact ha.
Qed.
End ClassMajorFrames.
Print Assumptions ClassMajorFrames.arguments.
