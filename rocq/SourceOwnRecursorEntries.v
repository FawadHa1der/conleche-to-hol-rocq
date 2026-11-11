(** The explicit own-class restriction bounds every actual generated
    entry's member. This is a consequence of the executed class reader and
    normal-form/rule loops; it is not an assumption about their ordering.
    Auxiliary nested classes still require their separate model proof. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SourceOwnTargets ClassFieldBounds RecursorBatchFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceOwnRecursorEntries.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem checked:forall ops env1 env2 envR p params ctors rd initial tys table g recOf gens entries,
  checkBlockClasses ops env1 p params ctors=ret(rd,initial)->SourceOwnTargets.Own initial->
  classesNfs ops env2 p tys table initial=ret(genClasses g)->
  classRecsRulesOk ops env2 envR g recOf gens(readClasses rd)=ret entries->
  forall i cv major rhss,nth_error entries i=Some(cv,(major,rhss))->
  exists m,majorMember major=Some m /\m<InductiveBlocks.blockK p.
Proof.
  intros ops env1 env2 envR p params ctors rd initial tys table g recOf gens entries hc ho hn hr i cv major rhss he.
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _ hr i cv major rhss he)as[c[hv[hcl[hm hrun]]]].
  destruct(ClassFieldBounds.checked_bounds _ _ _ _ _ _ _ hc)as[hlen[hslots hclasses]].
  pose proof(ClassFieldBounds.classesNfs_length _ _ _ _ _ _ _ hn)as hlength.
  pose proof(proj1(Forall_forall _ _)hclasses c(nth_error_In _ _ hcl))as hb.
  rewrite <-hlength in hb.
  pose proof(SourceOwnTargets.normal_bound _ _ _ _ _ _ _ _
    (SourceOwnTargets.checked_bound _ _ _ _ _ _ _ hc ho)hn)as hbound.
  rewrite hm;exact(proj1(Forall_forall _ _)hbound _ (nth_In _ _ hb)).
Qed.
End SourceOwnRecursorEntries.
Print Assumptions SourceOwnRecursorEntries.checked.
