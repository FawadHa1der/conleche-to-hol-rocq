(** Exact stack suffixes and row positions during child admission. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockPositivity NestedPosDeriv SourcePosTree SourceNodeOwners.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeStackPositions.
Import BlockPositivity NestedPositivity.
Lemma inherited_suffix:forall A(extra prog:list A)i,i<=length prog->
  skipn(length(extra++prog)-i)(extra++prog)=skipn(length prog-i)prog.
Proof.
  intros A extra prog i bound;rewrite length_app,skipn_app,skipn_all2 by lia.
  replace(length extra+length prog-i-length extra)with(length prog-i)by lia;reflexivity.
Qed.
Lemma new_suffix:forall A(extra prog:list A)i,length prog<=i->
  exists middle,skipn(length(extra++prog)-i)(extra++prog)=middle++prog.
Proof.
  intros A extra prog i bound;exists(skipn(length(extra++prog)-i)extra);rewrite skipn_app.
  replace(length(extra++prog)-i-length extra)with 0 by(rewrite length_app;lia);reflexivity.
Qed.
Theorem group_position:forall ctx t i h,
  nth_error(rev(rev(SourceNodeOwners.group ctx t)++SourcePosTree.ancestor t))i=Some h->
  length(SourcePosTree.ancestor t)<=i->exists j p,
  nth_error(SourcePosTree.group t)j=Some p /\i=length(SourcePosTree.ancestor t)+j /\
  h=mkNestHole(mkNestKey(fst p)(keyLevels(SourcePosTree.key t))(keyArgs(SourcePosTree.key t)))
    (hiAt ctx(length(SourcePosTree.ancestor t))).
Proof.
  intros ctx t i h found bound;rewrite rev_app_distr,rev_involutive,nth_error_app2,length_rev in found by(rewrite length_rev;exact bound).
  unfold SourceNodeOwners.group,grpNews in found;rewrite nth_error_map in found.
  destruct(nth_error(SourcePosTree.group t)(i-length(SourcePosTree.ancestor t)))as[p|]eqn:selected;[|discriminate].
  inversion found;subst h;exists(i-length(SourcePosTree.ancestor t)),p;split;[exact selected|split;[lia|reflexivity]].
Qed.
End SourceNodeStackPositions.
Print Assumptions SourceNodeStackPositions.group_position.
