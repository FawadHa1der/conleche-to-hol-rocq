(** An outside recursor class retains the actual instantiated former and
    its checked universe comparison. Attaching normalized constructors
    preserves these data; no class/member positional identity is used. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  ClassSeedInputs.
Import ListNotations.
Unset Implicit Arguments.
Module ClassOutsideFacts.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Definition Holds env p m:=ClassSeedInputs.Outside env p m /\
  (majorMember m=None->exists s,
    targetOutsideInst env(majorInd m)(majorLevels m)(majorArgs m)=ret(majorNumIndices m,s) /\
    forall phi,Level_eval phi s=Level_eval phi(InductiveBlocks.bs_resSort p)).
Theorem target:forall env p ctors params fvs ty m,
  targetMajorOf env p ctors params fvs ty=ret m->Holds env p m.
Proof.
  intros env p ctors params fvs ty m run;split;[exact(ClassSeedInputs.target _ _ _ _ _ _ _ run)|].
  intro none;unfold targetMajorOf in run;destruct(getAppFn ty);try discriminate.
  destruct(InductiveBlocks.findNameIdx(InductiveBlocks.memberNames p)n)eqn:member.
  - repeat match type of run with bind _ _=ret _=>let x:=fresh "x" in let hx:=fresh "hx" in apply bind_ok in run as[x[hx run]]end.
    inversion run;subst m;discriminate.
  - apply bind_ok in run as[[][nonquot run]];apply bind_ok in run as[[np cs][container run]].
    apply bind_ok in run as[[][bounds run]];apply bind_ok in run as[[][occurs run]].
    apply bind_ok in run as[[ni s][instantiated run]];apply bind_ok in run as[ok[compared run]].
    apply bind_ok in run as[[][accepted run]];inversion run;subst m.
    exists s;split;[exact instantiated|].
    apply guard_ok in accepted as[accepted _];subst ok;unfold liftFueled in compared;apply unwrap_ok in compared.
    exact(UniverseCompare.isEquiv_sound _ _ compared).
Qed.
Theorem majors:forall keys ops env p ctors params ms,
  classMajors ops env p ctors params keys=ret ms->Forall(Holds env p)ms.
Proof.
  induction keys;intros ops env p ctors params ms run;cbn[classMajors]in run.
  - inversion run;constructor.
  - apply bind_ok in run as[m[head run]];apply bind_ok in run as[[][pins run]];
      apply bind_ok in run as[rest[tail run]];inversion run;subst ms.
    constructor;[exact(target _ _ _ _ _ _ _ head)|exact(IHkeys _ _ _ _ _ _ tail)].
Qed.
Theorem checked:forall ops env p params ctors rd ms,
  checkBlockClasses ops env p params ctors=ret(rd,ms)->Forall(Holds env p)ms.
Proof.
  intros ops env p params ctors rd ms run;unfold checkBlockClasses in run.
  apply bind_ok in run as[reading[read_run run]];apply bind_ok in run as[keys[key_run run]];
    apply bind_ok in run as[majors'[major_run run]];apply bind_ok in run as[[][coverage run]].
  inversion run;subst majors';exact(majors _ _ _ _ _ _ _ major_run).
Qed.
Theorem normal_forms:forall ops env p tys table ms out,
  Forall(Holds env p)ms->classesNfs ops env p tys table ms=ret out->Forall(Holds env p)out.
Proof.
  intros ops env p tys table ms;induction ms;intros out facts run;cbn[classesNfs]in run.
  - inversion run;constructor.
  - inversion facts as[|? ? head tail];subst;apply bind_ok in run as[es[normal run]];
      apply bind_ok in run as[rest[more run]];inversion run;subst out.
    constructor;[exact head|exact(IHms _ tail more)].
Qed.
End ClassOutsideFacts.
Print Assumptions ClassOutsideFacts.checked.
Print Assumptions ClassOutsideFacts.normal_forms.
