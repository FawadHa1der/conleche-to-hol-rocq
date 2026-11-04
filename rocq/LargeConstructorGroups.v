(** Singleton group sizes are derived from the actual constructor loop
    and the executed large-elimination recursor guard. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  ConstructorGroupFacts LargeEliminationGuard.
Import ListNotations.
Unset Implicit Arguments.
Module LargeConstructorGroups.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem counts:forall ops env0 env p members css sorts,
  checkBlockCtors ops env0 env p members=ret(css,sorts)->map fst members=InductiveBlocks.bs_members p->
  forall classops classenv nested params tbl rd ms cvs block out,
  genRecCheck classops classenv p nested params tbl rd ms cvs block=ret out->
  InductiveBlocks.bs_large p=true->forall phi,Level_eval phi(InductiveBlocks.bs_resSort p)=0->
  forall cs,In cs css->length cs<=1.
Proof.
  intros ops env0 env p members css sorts hc hm classops classenv nested params tbl rd ms cvs block out hr hl phi hz cs hcs.
  destruct(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ hc)as[he hrows];rewrite he in hcs.
  apply in_map_iff in hcs as[[member cv][heq hin]];cbn[fst]in heq;subst cs.
  apply(LargeEliminationGuard.generated_member _ _ _ _ _ _ _ _ _ _ _ hr hl phi hz member).
  rewrite <-hm;apply in_map_iff;exists(member,cv);auto.
Qed.
End LargeConstructorGroups.
Print Assumptions LargeConstructorGroups.counts.
