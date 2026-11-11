(** Every actual class retains exactly the common checked parameter
    openers. The default row is empty, so the useful bound also holds
    before the independently checked class-index bound is applied. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck ClassOpenersFrames.
Import ListNotations.
Unset Implicit Arguments.
Module ClassOpenerCount.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem majors:forall keys ops env p ctors params ms,
  classMajors ops env p ctors params keys=ret ms->Forall(fun m=>majorOpeners m=params)ms.
Proof.
  induction keys;intros ops env p ctors params ms run;cbn[classMajors]in run.
  - inversion run;constructor.
  - apply bind_ok in run as[m[checked run]];apply bind_ok in run as[[][pins run]];apply bind_ok in run as[rest[tail run]].
    inversion run;subst;constructor;[eapply ClassOpenersFrames.target;exact checked|eapply IHkeys;exact tail].
Qed.
Theorem classes:forall ops env p params ctors rd ms,
  checkBlockClasses ops env p params ctors=ret(rd,ms)->Forall(fun m=>majorOpeners m=params)ms.
Proof.
  intros ops env p params ctors rd ms run;unfold checkBlockClasses in run.
  apply bind_ok in run as[rd'[read run]];apply bind_ok in run as[keys[keyed run]];apply bind_ok in run as[majors'[checked run]].
  apply bind_ok in run as[[][guarded run]];inversion run;subst;eapply majors;exact checked.
Qed.
Theorem normals:forall ms ops env p tys table out params,
  classesNfs ops env p tys table ms=ret out->Forall(fun m=>majorOpeners m=params)ms->Forall(fun m=>majorOpeners m=params)out.
Proof.
  induction ms;intros ops env p tys table out params run before;cbn[classesNfs]in run.
  - inversion run;constructor.
  - inversion before as[|m ms' first restBefore];subst;apply bind_ok in run as[es[recorded run]];apply bind_ok in run as[rest[tail run]].
    inversion run;subst;constructor;[reflexivity|eapply IHms;eassumption].
Qed.
Lemma nth_bound:forall ms params,Forall(fun m=>majorOpeners m=params)ms->forall t,
  length(majorOpeners(nth t ms defaultMajor))<=length params.
Proof.
  intros ms params all;induction all;intros[|t];cbn[nth];try(change(0<=length params);lia).
  - rewrite H;lia.
  - apply IHall.
Qed.
Theorem checked:forall ops env p params ctors rd ms tys table out,
  checkBlockClasses ops env p params ctors=ret(rd,ms)->classesNfs ops env p tys table ms=ret out->
  length params=InductiveBlocks.bs_nP p->forall t,
  length(majorOpeners(nth t out defaultMajor))<=InductiveBlocks.bs_nP p+InductiveBlocks.blockK p.
Proof.
  intros ops env p params ctors rd ms tys table out classesRun normalsRun count t.
  pose proof(nth_bound out params(normals _ _ _ _ _ _ _ _ normalsRun(classes _ _ _ _ _ _ _ classesRun))t)as bound;lia.
Qed.
End ClassOpenerCount.
Print Assumptions ClassOpenerCount.checked.
