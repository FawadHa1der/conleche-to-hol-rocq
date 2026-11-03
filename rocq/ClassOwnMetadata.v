(** Own-class metadata is recovered from the actual target reader and is
    preserved when normal forms are attached. These equations connect the
    generated motive/recursor telescopes to the member's stored signature. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck FormerReplacementReading.
Import ListNotations.
Unset Implicit Arguments.
Module ClassOwnMetadata.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Definition Own p ctors pfvs m:=forall t,majorMember m=Some t->
  majorInd m=nth t(InductiveBlocks.memberNames p)NAnon /\
  majorLevels m=map LParam(InductiveBlocks.blockLps p) /\
  majorArgs m=firstn(InductiveBlocks.bs_nP p)pfvs /\
  majorNumParams m=InductiveBlocks.bs_nP p /\
  majorNumIndices m=InductiveBlocks.ms_nIdx(nth t(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember) /\
  majorCtors m=nth t ctors[] /\ majorOpeners m=pfvs.
Theorem target_own:forall env p ctors pfvs ty m,
  targetMajorOf env p ctors pfvs pfvs ty=ret m->Own p ctors pfvs m.
Proof.
  intros env p ctors pfvs ty m hr t ht;unfold targetMajorOf in hr;destruct(getAppFn ty);try discriminate.
  destruct(InductiveBlocks.findNameIdx(InductiveBlocks.memberNames p)n)as[q|]eqn:hq.
  - apply bind_ok in hr as[ms[hms hr]];apply bind_ok in hr as[cs[hcs hr]];apply bind_ok in hr as[[] [hg hr]].
    inversion hr;subst m;cbn[majorMember]in ht;inversion ht;subst t.
    apply unwrap_ok in hms,hcs;apply guard_ok in hg as[hg _];apply andb_true_iff in hg as[hl hp].
    apply FormerReplacementReading.levelListEq_sound in hl;apply InductiveBlocks.findNameIdx_sound in hq.
    cbn[majorInd majorLevels majorArgs majorNumParams majorNumIndices majorCtors majorOpeners].
    rewrite(nth_error_nth _ _ NAnon hq),(nth_error_nth _ _ InductiveBlocks.defaultMember hms),(nth_error_nth _ _ [] hcs),hl.
    repeat split;reflexivity.
  - apply bind_ok in hr as[[] [hg hr]];apply bind_ok in hr as[q[hq' hr]];
      apply bind_ok in hr as[[] [hd hr]];apply bind_ok in hr as[[] [ho hr]];
      apply bind_ok in hr as[r[hinst hr]];apply bind_ok in hr as[ok[he hr]];apply bind_ok in hr as[[] [hg' hr]].
    inversion hr;subst;discriminate.
Qed.
Theorem classMajors_own:forall ops env p ctors pfvs keys ms,
  classMajors ops env p ctors pfvs keys=ret ms->Forall(Own p ctors pfvs)ms.
Proof.
  intros ops env p ctors pfvs keys;induction keys;intros ms hr;cbn[classMajors]in hr.
  - inversion hr;constructor.
  - apply bind_ok in hr as[m[hm hr]];apply bind_ok in hr as[[] [hp hr]];apply bind_ok in hr as[rest[hrest hr]];inversion hr;subst.
    constructor;[exact(target_own _ _ _ _ _ _ hm)|exact(IHkeys _ hrest)].
Qed.
Theorem checked_own:forall ops env p params ctors rd ms,
  checkBlockClasses ops env p params ctors=ret(rd,ms)->Forall(Own p ctors params)ms.
Proof.
  intros ops env p params ctors rd ms hr;unfold checkBlockClasses in hr.
  apply bind_ok in hr as[rd'[hread hr]];apply bind_ok in hr as[keys[hkeys hr]];
    apply bind_ok in hr as[majors[hmaj hr]];apply bind_ok in hr as[[] [hg hr]];inversion hr;subst.
  exact(classMajors_own _ _ _ _ _ _ _ hmaj).
Qed.
Theorem classesNfs_own:forall ops env p tys table ms out ctors params,
  Forall(Own p ctors params)ms->classesNfs ops env p tys table ms=ret out->Forall(Own p ctors params)out.
Proof.
  intros ops env p tys table ms;induction ms;intros out ctors params hm hr;cbn[classesNfs]in hr.
  - inversion hr;constructor.
  - inversion hm as[|? ? ha ht];subst;apply bind_ok in hr as[es[he hr]];apply bind_ok in hr as[rest[hrest hr]];inversion hr;subst.
    constructor;[exact ha|exact(IHms _ _ _ ht hrest)].
Qed.
End ClassOwnMetadata.
Print Assumptions ClassOwnMetadata.checked_own.
