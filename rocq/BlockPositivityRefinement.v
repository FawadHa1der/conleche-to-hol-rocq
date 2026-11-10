(** Successful positivity runs are monotone in their core operations.
    This covers recursive nested containers, root groups and outside seeds. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity ResultRefinement BlockStageRefinement.
Import ListNotations.
Unset Implicit Arguments.
Module BlockPositivityRefinement.
Import BlockInstallation BlockPositivity ResultRefinement.
Definition Walks(r p:Walk):Prop:=forall prog dep kb e st,Refines(r prog dep kb e st)(p prog dep kb e st).
Ltac step:=apply bind_refines;[|intro].
Theorem fields:forall r p,Walks r p->forall prog base n j cur st,
  Refines(nestFields r prog base n j cur st)(nestFields p prog base n j cur st).
Proof.
  intros r p hr prog base n;induction n;intros j cur st;cbn[nestFields];[apply reflexive|].
  destruct cur;try apply reflexive;step;[apply hr|];step;[apply IHn|apply reflexive].
Qed.
Section Operations.
Variables(o o':CheckerOps).
Hypothesis ops:OpsRefines o o'.
Theorem ctors:forall ctx env r p,(forall e,Walks(r e)(p e))->forall prog hi us ds names holes cs st,
  Refines(nestCtors ctx o env r prog hi us ds names holes cs st)(nestCtors ctx o' env p prog hi us ds names holes cs st).
Proof.
  intros ctx env r p hr prog hi us ds names holes cs;induction cs as[|[cv nf]cs ih];intro st;cbn[nestCtors];[apply reflexive|].
  step;[apply reflexive|];step;[apply reflexive|];step;[eapply infer_refines;exact ops|];step;[eapply sort_refines;exact ops|].
  apply bind_refines;[apply fields,hr|intros[ks[nds[cur st']]]].
  step;[apply reflexive|];step;[apply reflexive|];step;[apply ih|apply reflexive].
Qed.
Theorem frame:forall ctx env r p,Walks r p->forall prog hi us ds np grp st,
  Refines(nestFrame ctx o env r prog hi us ds np grp st)(nestFrame ctx o' env p prog hi us ds np grp st).
Proof.
  intros;unfold nestFrame;step;[eapply infer_refines;exact ops|];step;[apply reflexive|];step;[apply ctors;intro;assumption|apply reflexive].
Qed.
Theorem new:forall ctx env r p,Walks r p->forall prog kb n us ds np cty st,
  Refines(nestContNew ctx o env r prog kb n us ds np cty st)(nestContNew ctx o' env p prog kb n us ds np cty st).
Proof. intros;unfold nestContNew;step;[apply reflexive|];step;[apply frame;assumption|apply reflexive]. Qed.
Theorem key:forall ctx env r p,Walks r p->forall prog kb n us ds np cty st,
  Refines(nestContKey ctx o env r prog kb n us ds np cty st)(nestContKey ctx o' env p prog kb n us ds np cty st).
Proof.
  intros;unfold nestContKey;destruct(existsb _ _);[apply reflexive|];destruct(andb _ _);[apply reflexive|apply new;assumption].
Qed.
Theorem cont:forall ctx env r p,Walks r p->forall prog kb n us args st,
  Refines(nestCont ctx o env r prog kb n us args st)(nestCont ctx o' env p prog kb n us args st).
Proof.
  intros;unfold nestCont;step;[apply reflexive|];step;[apply reflexive|];step;[apply reflexive|];step;[apply reflexive|].
  step;[apply reflexive|];step;[apply reflexive|apply key;assumption].
Qed.
Theorem pos:forall env ctx fuel,Walks(nestPos o env ctx fuel)(nestPos o' env ctx fuel).
Proof.
  intros env ctx fuel;induction fuel as[|fuel ih];intros prog dep kb e st;cbn[nestPos];[apply reflexive|].
  step;[eapply whnf_refines;exact ops|];destruct(negb _);[apply reflexive|].
  destruct a;cbn[getAppFn];try apply reflexive.
  - step;[apply reflexive|];step;[apply cont;exact ih|apply reflexive].
  - destruct(getAppFn a1);try apply reflexive.
    step;[apply reflexive|];step;[apply cont;exact ih|apply reflexive].
  - step;[apply reflexive|];step;[apply ih|apply reflexive].
Qed.
Theorem root:forall env ctx holes css st,
  Refines(nestRoot o env ctx holes css st)(nestRoot o' env ctx holes css st).
Proof.
  intros env ctx holes css;induction css;intro st;cbn[nestRoot];[apply reflexive|].
  step;[apply ctors;intro;apply pos|];step;[apply IHcss|apply reflexive].
Qed.
Theorem seeds:forall env ctx seeds st,Refines(nestSeeds o env ctx seeds st)(nestSeeds o' env ctx seeds st).
Proof.
  intros env ctx seeds;induction seeds as[|[k np]seeds ih];intro st;cbn[nestSeeds];[apply reflexive|].
  step;[apply reflexive|];step;[apply key,pos|apply ih].
Qed.
Theorem sorts:forall env ctx cs os,Refines(checkAbsCtorSorts o env ctx cs os)(checkAbsCtorSorts o' env ctx cs os).
Proof.
  intros env ctx cs;induction cs;intros[|x os];cbn[checkAbsCtorSorts];try apply reflexive.
  step;[apply reflexive|];step;[apply reflexive|];step;[apply BlockStageRefinement.fields;exact ops|apply IHcs].
Qed.
Theorem all_sorts:forall env ctx css oss,Refines(checkAbsCtorSortsAll o env ctx css oss)(checkAbsCtorSortsAll o' env ctx css oss).
Proof.
  intros env ctx css;induction css;intros[|os oss];cbn[checkAbsCtorSortsAll];try apply reflexive.
  step;[apply sorts|apply IHcss].
Qed.
Theorem block:forall env find p cvs css,
  Refines(checkBlockPositivity o env find p cvs css)(checkBlockPositivity o' env find p cvs css).
Proof.
  intros;unfold checkBlockPositivity;apply bind_refines;[apply reflexive|intros[ctx holes]].
  step;[apply reflexive|];step;[apply root|];step;[apply all_sorts|apply reflexive].
Qed.
End Operations.
End BlockPositivityRefinement.
Print Assumptions BlockPositivityRefinement.block.
