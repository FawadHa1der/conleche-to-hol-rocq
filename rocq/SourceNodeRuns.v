(** Every flattened positivity node retains its actual source frame
    derivation, its key's group membership, and the checked ancestor
    scope. Cached visits retain the root ancestor rather than incorrectly
    claiming their occurrence stack is the frame used by the walk. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv SourcePosTree MajorPreparation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeRuns.
Import BlockInstallation BlockPositivity NestedPositivity.
Definition Runs ops env ctx t:=
  PosD ops env ctx(frame(SourcePosTree.ancestor t)(keyLevels(SourcePosTree.key t))
    (keyArgs(SourcePosTree.key t))(SourcePosTree.group t))(SourcePosTree.children t) /\
  In(keyName(SourcePosTree.key t))(map fst(SourcePosTree.group t)) /\
  (SourcePosTree.ancestor t=SourcePosTree.occurrence t \/SourcePosTree.ancestor t=[]) /\
  Forall(fun e=>bvarBound e=0 /\fvarRange e<=hiAt ctx(length(SourcePosTree.ancestor t)) /\
    MajorPreparation.wscopedB(hiAt ctx(length(SourcePosTree.ancestor t)))e=true)(keyArgs(SourcePosTree.key t)).
Definition Forest ops env ctx ts:=Forall(Runs ops env ctx)(SourcePosTree.forest ts).
Lemma append:forall ops env ctx ts us,Forest ops env ctx ts->Forest ops env ctx us->Forest ops env ctx(ts++us).
Proof. intros;unfold Forest,SourcePosTree.forest in *;rewrite flat_map_app;apply Forall_app;auto. Qed.
Lemma node:forall ops env ctx occ anc key grp kids,
  Runs ops env ctx(NestedPositivity.node occ anc key grp kids)->Forest ops env ctx kids->
  Forest ops env ctx[NestedPositivity.node occ anc key grp kids].
Proof.
  intros;unfold Forest,SourcePosTree.forest in *;cbn[flat_map SourcePosTree.nodes];rewrite app_nil_r;constructor;assumption.
Qed.
Theorem derived:forall ops env ctx j ts,PosD ops env ctx j ts->Forest ops env ctx ts.
Proof.
  intros ops env ctx j ts deriv;induction deriv.
  - constructor.
  - exact IHderiv.
  - constructor.
  - constructor.
  - apply node;[|exact IHderiv].
    unfold Runs;cbn[SourcePosTree.ancestor SourcePosTree.occurrence SourcePosTree.key SourcePosTree.group SourcePosTree.children keyLevels keyArgs keyName].
    split;[exact deriv|split].
    + destruct grp as[|[name ty]rest];[discriminate|cbn[hd_error]in H10;inversion H10;subst;left;reflexivity].
    + split;[left;reflexivity|apply Forall_forall;intros x member;destruct(H7 x member);auto].
  - apply node;[|exact IHderiv].
    unfold Runs;cbn[SourcePosTree.ancestor SourcePosTree.occurrence SourcePosTree.key SourcePosTree.group SourcePosTree.children keyLevels keyArgs keyName].
    split;[exact deriv|split;[exact H10|split;[right;reflexivity|]]].
    apply Forall_forall;intros x member;destruct(H7 x member);auto.
  - exact IHderiv.
  - constructor.
  - apply append;assumption.
  - constructor.
  - apply append;assumption.
  - apply node;[|exact IHderiv].
    unfold Runs;cbn[SourcePosTree.ancestor SourcePosTree.occurrence SourcePosTree.key SourcePosTree.group SourcePosTree.children keyLevels keyArgs keyName].
    split;[exact deriv|split;[exact H5|split;[left;reflexivity|]]].
    apply Forall_forall;intros x member;destruct(H2 x member);auto.
Qed.
Theorem reached:forall ops env ctx j ts t,PosD ops env ctx j ts->SourcePosTree.Reached ts t->Runs ops env ctx t.
Proof.
  intros ops env ctx j ts t deriv reached.
  exact(proj1(Forall_forall _ _)(derived ops env ctx j ts deriv)t(SourcePosTree.reached_in ts t reached)).
Qed.
End SourceNodeRuns.
Print Assumptions SourceNodeRuns.derived.
