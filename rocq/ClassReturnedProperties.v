(** The returned recursor rows select actual checked classes. The source
    class reader supplies index bounds; recursor order need not coincide
    with class order or mutual member order. Properties insensitive to
    attached constructor normal forms transfer to every returned row. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  ClassFieldBounds SourceRecursorWitness RecursorBatchFacts.
Import ListNotations.
Unset Implicit Arguments.
Module ClassReturnedProperties.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Section Properties.
Variable property:TargetMajor->Prop.
Hypothesis stable:forall m es,property m->property(majorWithNfs m es).
Lemma normal_forms:forall ops env p tys table ms out,Forall property ms->
  classesNfs ops env p tys table ms=ret out->Forall property out.
Proof.
  intros ops env p tys table ms;induction ms;intros out holds run;cbn[classesNfs]in run.
  - inversion run;constructor.
  - inversion holds as[|? ? head rest];subst;apply bind_ok in run as[es[normal run]];
      apply bind_ok in run as[more[tail result]];inversion result;subst out.
    constructor;[exact(stable a es head)|exact(IHms _ rest tail)].
Qed.
Theorem rules:forall ops envT envR g recOf cvs classes out,
  Forall property(genClasses g)->Forall(fun c=>c<length(genClasses g))classes->
  classRecsRulesOk ops envT envR g recOf cvs classes=ret out->
  Forall(fun row=>property(fst(snd row)))out.
Proof.
  intros ops envT envR g recOf cvs classes out holds bounds run;apply Forall_forall;
    intros[cv[major rhss]]belongs;apply In_nth_error in belongs as[i row].
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _ run i cv major rhss row)
    as[c[found[chosen[equal checked]]]].
  cbn[fst snd];rewrite equal;apply(proj1(Forall_forall _ _)holds).
  apply nth_In;exact(proj1(Forall_forall _ _)bounds c(nth_error_In _ _ chosen)).
Qed.
Theorem generated:forall ops env1 env2 p params ctors rd initial nested table cvs block out,
  checkBlockClasses ops env1 p params ctors=ret(rd,initial)->Forall property initial->
  genRecCheck ops env2 p nested params table rd initial cvs block=ret out->
  Forall(fun row=>property(fst(snd row)))out.
Proof.
  intros ops env1 env2 p params ctors rd initial nested table cvs block out checked holds run.
  destruct(SourceRecursorWitness.extract _ _ _ _ _ _ _ _ _ _ _ run)as[g[pre[gens facts]]].
  pose proof(SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as normal.
  pose proof(SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as returned.
  destruct(ClassFieldBounds.checked_bounds _ _ _ _ _ _ _ checked)as[count[slots bounds]].
  pose proof(ClassFieldBounds.classesNfs_length _ _ _ _ _ _ _ normal)as same_length.
  rewrite <-same_length in bounds.
  exact(rules _ _ _ g _ _ _ _ (normal_forms _ _ _ _ _ _ _(holds)normal)bounds returned).
Qed.
End Properties.
End ClassReturnedProperties.
Print Assumptions ClassReturnedProperties.generated.
