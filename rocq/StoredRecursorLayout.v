(** Stored recursor layout follows the actual type-check and rule loops
    for every class, including auxiliary classes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockRecursorFacts RecursorBatchFacts.
Import ListNotations.
Unset Implicit Arguments.
Module StoredRecursorLayout.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem accepted:forall ops env envR p g classes gens out,
  classRecTysOk ops env g(InductiveBlocks.blockK p)(InductiveBlocks.bs_recs p)
    (map InductiveBlocks.rs_cvR(InductiveBlocks.bs_recs p))classes=ret gens->
  classRecsRulesOk ops env envR g(classRecOf classes gens)gens classes=ret out->
  forall i cv major rhss,nth_error out i=Some(cv,(major,rhss))->
  InductiveBlocks.rulePrefixAt p i=genNumParams g+length(genSlots g) /\
  InductiveBlocks.majorIdxAt p i=InductiveBlocks.rulePrefixAt p i+majorNumIndices major /\
  InductiveBlocks.rulePrefixAt p i<=InductiveBlocks.majorIdxAt p i.
Proof.
  intros ops env envR p g classes gens out ht hr i cv major rhss hout.
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _ hr i cv major rhss hout)as[c[hcv[hcl[hm hrr]]]].
  destruct(RecursorBatchFacts.types_indexed _ _ _ _ _ _ _ _ ht i cv hcv)as[rc[incoming[c'[hrc[hinc[hcl' hty]]]]]].
  assert(c'=c)by congruence;subst c'.
  destruct(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ hty)as[_[hrp[hmi rest]]].
  unfold InductiveBlocks.rulePrefixAt,InductiveBlocks.majorIdxAt;
    rewrite(nth_error_nth _ _ InductiveBlocks.defaultRec hrc),hmi,hrp,<-hm;repeat split;lia.
Qed.
End StoredRecursorLayout.
Print Assumptions StoredRecursorLayout.accepted.
