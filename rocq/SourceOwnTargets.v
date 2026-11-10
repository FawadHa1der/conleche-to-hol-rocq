(** Own-member classes determine every checked recursor target. The
    selected class index is bounded by the actual reader, and its member
    index is bounded by the actual target lookup. No class/member ordering
    identity or caller-supplied recursor-target bound is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockRecursorFacts ClassMajorFacts ClassFieldBounds SourceRecursorWitness.
Import ListNotations.
Unset Implicit Arguments.
Module SourceOwnTargets.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Module B:=InductiveBlocks.
Definition Own ms:=Forall(fun m=>exists t,majorMember m=Some t)ms.
Definition Bounded k ms:=Forall(fun m=>exists t,majorMember m=Some t /\t<k)ms.
Lemma checked_bound:forall ops env p params ctors rd ms,
  checkBlockClasses ops env p params ctors=ret(rd,ms)->Own ms->Bounded(B.blockK p)ms.
Proof.
  intros ops env p params ctors rd ms hr ho;unfold checkBlockClasses in hr.
  apply bind_ok in hr as[rd'[hread hr]];apply bind_ok in hr as[keys[hkeys hr]];
    apply bind_ok in hr as[majors[hmaj hr]];apply bind_ok in hr as[[][hg hr]];inversion hr;subst.
  apply Forall_forall;intros m hm;apply In_nth_error in hm as[c hc].
  destruct(proj1(Forall_forall _ _)ho m(nth_error_In _ _ hc))as[t ht].
  exists t;split;[exact ht|exact(ClassMajorFacts.classMajors_bounds _ _ _ _ _ _ _ hmaj c m t hc ht)].
Qed.
Lemma normal_bound:forall ops env p tys table ms out k,
  Bounded k ms->classesNfs ops env p tys table ms=ret out->Bounded k out.
Proof.
  intros ops env p tys table ms;induction ms as[|m ms ih];intros out k hb hr;cbn[classesNfs]in hr.
  - inversion hr;constructor.
  - inversion hb as[|? ? hm ht];subst.
    apply bind_ok in hr as[es[he hr]];apply bind_ok in hr as[rest[hrest hr]];inversion hr;subst.
    constructor;[exact hm|exact(ih rest k ht hrest)].
Qed.
Lemma types_targets:forall ops env g k rcs incoming cs gens,
  Bounded k(genClasses g)->Forall(fun c=>c<length(genClasses g))cs->
  classRecTysOk ops env g k rcs incoming cs=ret gens->Forall(fun rc=>B.rs_tgt rc<k)rcs.
Proof.
  intros ops env g k rcs;induction rcs as[|rc rcs ih];intros incoming cs gens hb hc hr;[constructor|].
  destruct incoming as[|cv incoming];[discriminate|];destruct cs as[|c cs];[discriminate|].
  inversion hc as[|? ? hcb htail];subst;cbn[classRecTysOk]in hr.
  apply bind_ok in hr as[v[hv hr]];apply bind_ok in hr as[vs[hvs hr]].
  constructor;[|exact(ih incoming cs vs hb htail hvs)].
  destruct(proj1(Forall_forall _ _)hb(nth c(genClasses g)defaultMajor)(nth_In _ _ hcb))as[t[ht hbound]].
  pose proof(proj1(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ hv))as he;rewrite ht in he;lia.
Qed.
Theorem generated:forall ops env1 env2 p params ctors rd initial nested table cvs block out,
  checkBlockClasses ops env1 p params ctors=ret(rd,initial)->Own initial->
  genRecCheck ops env2 p nested params table rd initial cvs block=ret out->
  forall rc,In rc(B.bs_recs p)->B.rs_tgt rc<B.blockK p.
Proof.
  intros ops env1 env2 p params ctors rd initial nested table cvs block out hc ho hg.
  destruct(SourceRecursorWitness.extract _ _ _ _ _ _ _ _ _ _ _ hg)as[g[pre[gens hf]]].
  pose proof(SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf)as hn.
  pose proof(SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf)as ht.
  destruct(ClassFieldBounds.checked_bounds _ _ _ _ _ _ _ hc)as[hlen[hslots hclasses]].
  pose proof(ClassFieldBounds.classesNfs_length _ _ _ _ _ _ _ hn)as hlength.
  rewrite <-hlength in hclasses.
  pose proof(types_targets ops env2 g(B.blockK p)(B.bs_recs p)_ _ gens
    (normal_bound _ _ _ _ _ _ _ _(checked_bound _ _ _ _ _ _ _ hc ho)hn)hclasses ht)as htargets.
  intros rc hrc;exact(proj1(Forall_forall _ _)htargets rc hrc).
Qed.
End SourceOwnTargets.
Print Assumptions SourceOwnTargets.generated.
