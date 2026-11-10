(** Class major records retain the exact canonical parameter openers.
    Attaching positivity normal forms does not alter those input frames. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck SourceFrame HoleBindingSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module ClassOpenersFrames.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame.
Definition Opened m:=Forall(Frame(length(majorOpeners m)))(majorOpeners m).
Theorem target:forall env p ctors params fvs ty m,
  targetMajorOf env p ctors params fvs ty=ret m->majorOpeners m=params.
Proof.
  intros env p ctors params fvs ty m hr;unfold targetMajorOf in hr;destruct(getAppFn ty);try discriminate.
  destruct(InductiveBlocks.findNameIdx _ _);
    repeat match type of hr with bind _ _=ret _=>let v:=fresh "v" in let h:=fresh "h" in apply bind_ok in hr as[v[h hr]] end;
    inversion hr;reflexivity.
Qed.
Theorem majors:forall keys ops env p ctors params ms,Forall(Frame(length params))params->
  classMajors ops env p ctors params keys=ret ms->Forall Opened ms.
Proof.
  intro keys;induction keys;intros ops env p ctors params ms hp hr;cbn[classMajors]in hr.
  - inversion hr;constructor.
  - apply bind_ok in hr as[m[hm hr]];apply bind_ok in hr as[[][hpin hr]];apply bind_ok in hr as[rest[ht hr]];inversion hr;subst ms.
    constructor;[unfold Opened;rewrite(target _ _ _ _ _ _ _ hm);exact hp|eapply IHkeys;eassumption].
Qed.
Theorem classes:forall ops env p ctors params rd ms,Forall(Frame(length params))params->
  checkBlockClasses ops env p params ctors=ret(rd,ms)->Forall Opened ms.
Proof.
  intros ops env p ctors params rd ms hp hr;unfold checkBlockClasses in hr.
  apply bind_ok in hr as[reading[hd hr]];apply bind_ok in hr as[keys[hk hr]];apply bind_ok in hr as[majors'[hm hr]].
  apply bind_ok in hr as[[][hg hr]];inversion hr;subst majors';eapply majors;eassumption.
Qed.
Theorem normals:forall ms ops env p tys table out,Forall Opened ms->
  classesNfs ops env p tys table ms=ret out->Forall Opened out.
Proof.
  intro ms;induction ms;intros ops env p tys table out hs hr;cbn[classesNfs]in hr.
  - inversion hr;constructor.
  - inversion hs as[|m rest hm ht];subst;apply bind_ok in hr as[es[he hr]];apply bind_ok in hr as[rest[hrest hr]];
      inversion hr;subst out;constructor;[exact hm|eapply IHms;eassumption].
Qed.
Theorem nth_opened:forall ms c,Forall Opened ms->Opened(nth c ms defaultMajor).
Proof. intro ms;induction ms;intros[|c]hm;cbn[nth];try solve[constructor];inversion hm;subst;auto. Qed.
Theorem types_at:forall tys d,Forall(Frame 0)tys->Forall(Frame d)tys.
Proof. intros tys d ht;eapply Forall_impl;[|exact ht];intros e he;apply(HoleBindingSyntax.frame_mono 0);[lia|exact he]. Qed.
End ClassOpenersFrames.
Print Assumptions ClassOpenersFrames.classes.
