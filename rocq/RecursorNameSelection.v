(** Resolve the exact name chosen by classRecOf back to its original
    recursor shape, executed type check and final stored output position. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockRecursorFacts RecursorBatchFacts.
Import ListNotations.
Unset Implicit Arguments.
Module RecursorNameSelection.
Import BlockInstallation BlockRecursors GeneratedRecursorCheck.
Theorem selected:forall ops envT envR g p classes generated out target name,
  classRecTysOk ops envT g(InductiveBlocks.blockK p)(InductiveBlocks.bs_recs p)
    (map InductiveBlocks.rs_cvR(InductiveBlocks.bs_recs p))classes=ret generated->
  classRecsRulesOk ops envT envR g(classRecOf classes generated)generated classes=ret out->
  classRecOf classes generated target=Some name->
  exists i cv rc incoming major rhss,nth_error out i=Some(cv,(major,rhss)) /\ cv_name cv=name /\
    nth_error(InductiveBlocks.bs_recs p)i=Some rc /\
    classRecTyOk ops envT g(InductiveBlocks.blockK p)rc incoming target=ret cv.
Proof.
  intros ops envT envR g p classes generated out target name ht hr hn.
  destruct(BlockRecursorFacts.classRecTysOk_checked _ _ _ _ _ _ _ _ ht)as[hlen[_[hbound hchecked]]].
  pose proof(proj2(BlockRecursorFacts.classRecsRulesOk_generated _ _ _ _ _ _ _ _ hr))as hmap.
  rewrite firstn_all2 in hmap by lia.
  unfold classRecOf in hn;destruct(find _ _)as[i|]eqn:hi;try discriminate;inversion hn;subst name.
  apply find_some in hi as[hir hit];apply in_seq in hir;apply Nat.eqb_eq in hit.
  assert(hgen:nth_error generated i=Some(nth i generated InductiveBlocks.defaultCV))by(apply nth_error_nth';lia).
  destruct(RecursorBatchFacts.types_indexed _ _ _ _ _ _ _ _ ht i _ hgen)as[rc[incoming[c[hrc[hinc[hcl hty]]]]]].
  rewrite(nth_error_nth _ _ 0 hcl)in hit;subst c.
  assert(hiout:i<length out)by(rewrite <-hmap,length_map in hir;lia).
  destruct(nth_error out i)as[[cv[major rhss]]|]eqn:ho;[|apply nth_error_None in ho;lia].
  assert(he:cv=nth i generated InductiveBlocks.defaultCV).
  { pose proof(f_equal(fun xs=>nth_error xs i)hmap)as hh;cbn beta in hh;rewrite nth_error_map,ho,hgen in hh;inversion hh;reflexivity. }
  subst cv;exists i,(nth i generated InductiveBlocks.defaultCV),rc,incoming,major,rhss;repeat split;assumption||reflexivity.
Qed.
End RecursorNameSelection.
Print Assumptions RecursorNameSelection.selected.
