(** Own returned rows retain the checked member bound and the exact
    member metadata. Recursor position and member position are not
    identified: the generated recursor check supplies their connection. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  ClassOwnMetadata ClassMajorFacts SourceRecursorWitness SourceReturnedClassRows SourceTargetClasses.
Unset Implicit Arguments.
Module SourceReturnedOwnMetadata.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Lemma checked_bounds:forall ops env p params ctors rd ms,
  checkBlockClasses ops env p params ctors=ret(rd,ms)->
  Forall(fun major=>forall m,majorMember major=Some m->m<InductiveBlocks.blockK p)ms.
Proof.
  intros ops env p params ctors rd ms run;unfold checkBlockClasses in run.
  apply bind_ok in run as[rd'[read run]];apply bind_ok in run as[keys[keyRun run]];
    apply bind_ok in run as[majors[majorRun run]];apply bind_ok in run as[[][guard run]].
  inversion run;subst;apply Forall_forall;intros major member m own.
  apply In_nth_error in member as[c selected].
  exact(ClassMajorFacts.classMajors_bounds _ _ _ _ _ _ _ majorRun c major m selected own).
Qed.
Lemma normalized_bounds:forall ops env p tys table ms out,
  classesNfs ops env p tys table ms=ret out->
  Forall(fun major=>forall m,majorMember major=Some m->m<InductiveBlocks.blockK p)ms->
  Forall(fun major=>forall m,majorMember major=Some m->m<InductiveBlocks.blockK p)out.
Proof.
  intros ops env p tys table ms;induction ms;intros out run bounds;cbn[classesNfs]in run.
  - inversion run;constructor.
  - inversion bounds as[|? ? head tail];subst.
    apply bind_ok in run as[nfs[normals run]];apply bind_ok in run as[rest[remaining run]];
      inversion run;subst;constructor;[exact head|exact(IHms _ remaining tail)].
Qed.
Theorem checked:forall ops envI envC p params ctors rd initial nested table cvs block out g pre gens,
  checkBlockClasses ops envI p params ctors=ret(rd,initial)->
  SourceRecursorWitness.Facts ops envC p nested params table rd initial cvs block out g pre gens->
  forall c m,c<length out->majorMember(SourceTargetClasses.major out c)=Some m->
  m<InductiveBlocks.blockK p /\InductiveBlocks.recTgtAt p c=m /\
  ClassOwnMetadata.Own p ctors params(SourceTargetClasses.major out c).
Proof.
  intros ops envI envC p params ctors rd initial nested table cvs block out g pre gens classes facts c m bound own.
  pose proof(SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as normals.
  destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c bound)
    as[target[targetBound[reading[major[inClasses member]]]]].
  pose proof(normalized_bounds _ _ _ _ _ _ _ normals(checked_bounds _ _ _ _ _ _ _ classes))as bounds.
  pose proof(ClassOwnMetadata.classesNfs_own _ _ _ _ _ _ _ _ _
    (ClassOwnMetadata.checked_own _ _ _ _ _ _ _ classes)normals)as metadata.
  split;[exact(proj1(Forall_forall _ _)bounds _ inClasses m own)|split].
  - rewrite own in member;exact member.
  - exact(proj1(Forall_forall _ _)metadata _ inClasses).
Qed.
End SourceReturnedOwnMetadata.
Print Assumptions SourceReturnedOwnMetadata.checked.
