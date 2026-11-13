(** Actual PosD scopes every nested key at its insertion coordinate.
    This syntax invariant is independent of an admitted semantic value. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FlatPosMono NestedPosDeriv
  SourcePosTree SourceCallImages.
Import ListNotations.
Unset Implicit Arguments.
Module SourceProgressiveNodes.
Import BlockInstallation BlockPositivity NestedPositivity FlatPositivityMono.
Lemma empty:forall ctx,SourceCallImages.Progressive ctx[].
Proof. intros ctx i h found;destruct i;discriminate. Qed.
Lemma group:forall ctx prog us ds grp,
  SourceCallImages.Progressive ctx prog->Forall(Scoped(hiAt ctx(length prog)))ds->
  SourceCallImages.Progressive ctx(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog).
Proof.
  intros ctx prog us ds grp previous args i h found.
  rewrite rev_app_distr,rev_involutive in found.
  destruct(Nat.lt_ge_cases i(length prog))as[old|new].
  - rewrite nth_error_app1 in found by(rewrite length_rev;exact old);exact(previous i h found).
  - rewrite nth_error_app2 in found by(rewrite length_rev;exact new).
    unfold grpNews in found;rewrite nth_error_map in found.
    destruct(nth_error grp(i-length(rev prog)))as[p|]eqn:member;try discriminate;inversion found;subst h.
    cbn[holeKey keyArgs];apply Forall_forall;intros e inside.
    destruct(proj1(Forall_forall _ _)args e inside)as[range closed];split;[unfold hiAt in *;lia|exact closed].
Qed.
Definition Node ctx t:=SourceCallImages.Progressive ctx(SourcePosTree.occurrence t)/\
  SourceCallImages.Progressive ctx(SourcePosTree.ancestor t).
Definition Forest ctx trees:=Forall(Node ctx)(SourcePosTree.forest trees).
Definition Result ctx j trees:=match j with
  |field prog _ _ _ _ _|tele prog _ _ _ _ _ _ _|ctors prog _ _ _ _ _ _=>
    SourceCallImages.Progressive ctx prog->Forest ctx trees
  |frame prog _ ds _=>SourceCallImages.Progressive ctx prog->
    Forall(Scoped(hiAt ctx(length prog)))ds->Forest ctx trees
  |seed _=>Forest ctx trees end.
Lemma append:forall ctx ts us,Forest ctx ts->Forest ctx us->Forest ctx(ts++us).
Proof. intros;unfold Forest,SourcePosTree.forest in *;rewrite flat_map_app;apply Forall_app;auto. Qed.
Lemma node:forall ctx occ anc key grp kids,
  SourceCallImages.Progressive ctx occ->SourceCallImages.Progressive ctx anc->Forest ctx kids->
  Forest ctx[NestedPositivity.node occ anc key grp kids].
Proof.
  intros;unfold Forest,SourcePosTree.forest in *;cbn[flat_map SourcePosTree.nodes];rewrite app_nil_r.
  constructor;[exact(conj H H0)|exact H1].
Qed.
Lemma scopes:forall ds d,(forall x,In x ds->bvarBound x=0/\fvarRange x<=d)->Forall(Scoped d)ds.
Proof. intros ds d args;apply Forall_forall;intros x member;destruct(args x member);split;assumption. Qed.
Theorem derived:forall ops env ctx j trees,PosD ops env ctx j trees->Result ctx j trees.
Proof.
  intros ops env ctx j trees deriv;induction deriv;cbn[Result]in *.
  - intros;constructor.
  - exact IHderiv.
  - intros;constructor.
  - intros;constructor.
  - intro prior;apply node;[exact prior|exact prior|apply IHderiv;[exact prior|exact(scopes _ _ H7)]].
  - intro prior;apply node;[exact prior|apply empty|apply IHderiv;[apply empty|exact(scopes _ _ H7)]].
  - intros prior args;apply IHderiv;apply group;assumption.
  - intros;constructor.
  - intro prior;apply append;[exact(IHderiv1 prior)|exact(IHderiv2 prior)].
  - intros;constructor.
  - intro prior;apply append;[exact(IHderiv1 prior)|exact(IHderiv2 prior)].
  - apply node;[apply empty|apply empty|apply IHderiv;[apply empty|exact(scopes _ _ H2)]].
Qed.
End SourceProgressiveNodes.
Print Assumptions SourceProgressiveNodes.derived.
