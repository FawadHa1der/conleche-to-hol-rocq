(** Successful class validation retains the actual outside parameter
    inference calls. Attaching constructor normal forms preserves them. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck.
Import ListNotations.
Unset Implicit Arguments.
Module ClassPinRuns.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Definition Holds ops env depth major:=majorMember major=None->
  targetPinTys ops env depth(majorArgs major)=ret tt /\
  exists ty,opInfer ops env depth(mkAppN(EConst(majorInd major)(majorLevels major))(majorArgs major))=ret ty.
Theorem pins:forall ops env depth major,targetMajorPins ops env depth major=ret tt->Holds ops env depth major.
Proof.
  intros ops env depth major run none;unfold targetMajorPins in run;rewrite none in run.
  apply bind_ok in run as[[][arguments run]];apply bind_ok in run as[ty[inferred result]];
    exact(conj arguments(ex_intro _ ty inferred)).
Qed.
Theorem majors:forall keys ops env p ctors params ms,
  classMajors ops env p ctors params keys=ret ms->Forall(Holds ops env(InductiveBlocks.bs_nP p))ms.
Proof.
  induction keys;intros ops env p ctors params ms run;cbn[classMajors]in run.
  - inversion run;constructor.
  - apply bind_ok in run as[m[head run]];apply bind_ok in run as[[][checked run]];
      apply bind_ok in run as[rest[tail run]];inversion run;subst ms.
    constructor;[exact(pins _ _ _ _ checked)|exact(IHkeys _ _ _ _ _ _ tail)].
Qed.
Theorem checked:forall ops env p params ctors rd ms,
  checkBlockClasses ops env p params ctors=ret(rd,ms)->Forall(Holds ops env(InductiveBlocks.bs_nP p))ms.
Proof.
  intros ops env p params ctors rd ms run;unfold checkBlockClasses in run.
  apply bind_ok in run as[reading[read_run run]];apply bind_ok in run as[keys[key_run run]];
    apply bind_ok in run as[majors'[major_run run]];apply bind_ok in run as[[][coverage run]].
  inversion run;subst majors';exact(majors _ _ _ _ _ _ _ major_run).
Qed.
Theorem normal_forms:forall ops env p tys table ms out,
  Forall(Holds ops env(InductiveBlocks.bs_nP p))ms->
  classesNfs ops env p tys table ms=ret out->Forall(Holds ops env(InductiveBlocks.bs_nP p))out.
Proof.
  intros ops env p tys table ms;induction ms;intros out facts run;cbn[classesNfs]in run.
  - inversion run;constructor.
  - inversion facts as[|? ? head tail];subst;apply bind_ok in run as[es[normal run]];
      apply bind_ok in run as[rest[more run]];inversion run;subst out.
    constructor;[exact head|exact(IHms _ tail more)].
Qed.
End ClassPinRuns.
Print Assumptions ClassPinRuns.checked.
