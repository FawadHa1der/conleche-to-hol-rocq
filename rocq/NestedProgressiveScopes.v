(** The actual full positivity derivation keeps every stack key scoped
    before its own slot, including cached visits with an empty ancestor.
    This is stronger than the executable whole-stack scope guard and is
    derived from the way fresh groups are pushed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FlatPosMono NestedPosDeriv
  SourcePosTree SourceCallImages.
Import ListNotations.
Unset Implicit Arguments.
Module NestedProgressiveScopes.
Import BlockInstallation BlockPositivity FlatPositivityMono NestedPositivity SourceCallImages.
Lemma empty:forall ctx,Progressive ctx[].
Proof. intros ctx i h found;destruct i;discriminate. Qed.
Lemma cons:forall ctx h prog,Progressive ctx prog->
  Forall(Scoped(hiAt ctx(length prog)))(keyArgs(holeKey h))->Progressive ctx(h::prog).
Proof.
  intros ctx h prog prior args i x found;cbn[rev]in found.
  destruct(Nat.lt_ge_cases i(length prog))as[low|high].
  - rewrite nth_error_app1 in found by(rewrite length_rev;exact low);exact(prior i x found).
  - rewrite nth_error_app2 in found by(rewrite length_rev;exact high);rewrite length_rev in found.
    destruct(i-length prog)eqn:offset;[|destruct n;discriminate].
    inversion found;subst x;replace i with(length prog)by lia;exact args.
Qed.
Lemma extend:forall ctx extra prog,Progressive ctx prog->
  Forall(fun h=>Forall(Scoped(hiAt ctx(length prog)))(keyArgs(holeKey h)))extra->Progressive ctx(extra++prog).
Proof.
  intros ctx extra;induction extra as[|h extra IH];intros prog prior all;[exact prior|].
  inversion all as[|? ? head tail];subst;apply cons;[exact(IH prog prior tail)|].
  apply Forall_forall;intros e inside;destruct(proj1(Forall_forall _ _)head e inside)as[range closed].
  split;[unfold hiAt in *;rewrite length_app;lia|exact closed].
Qed.
Lemma group:forall ctx prog us ds grp,Progressive ctx prog->
  Forall(Scoped(hiAt ctx(length prog)))ds->
  Progressive ctx(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog).
Proof.
  intros ctx prog us ds grp prior args;apply extend;[exact prior|apply Forall_rev].
  apply Forall_forall;intros h inside;apply in_map_iff in inside as[p[<- member]];exact args.
Qed.
Definition Node ctx t:=Progressive ctx(SourcePosTree.occurrence t) /\Progressive ctx(SourcePosTree.ancestor t).
Definition Forest ctx trees:=Forall(Node ctx)(SourcePosTree.forest trees).
Definition Result ctx j trees:=match j with
  |field prog _ _ _ _ _|tele prog _ _ _ _ _ _ _|ctors prog _ _ _ _ _ _=>Progressive ctx prog->Forest ctx trees
  |frame prog _ ds _=>Progressive ctx prog->Forall(Scoped(hiAt ctx(length prog)))ds->Forest ctx trees
  |seed _=>Forest ctx trees end.
Lemma append:forall ctx ts us,Forest ctx ts->Forest ctx us->Forest ctx(ts++us).
Proof. intros;unfold Forest,SourcePosTree.forest in *;rewrite flat_map_app;apply Forall_app;auto. Qed.
Lemma node:forall ctx occ anc key grp kids,Progressive ctx occ->Progressive ctx anc->Forest ctx kids->
  Forest ctx[NestedPositivity.node occ anc key grp kids].
Proof.
  intros;unfold Forest,SourcePosTree.forest in *;cbn[flat_map SourcePosTree.nodes];rewrite app_nil_r;constructor;[split;assumption|assumption].
Qed.
Lemma args:forall xs d,(forall x,In x xs->bvarBound x=0 /\fvarRange x<=d)->Forall(Scoped d)xs.
Proof. intros xs d all;apply Forall_forall;intros x inside;destruct(all x inside);split;assumption. Qed.
Theorem derived:forall ops env ctx j trees,PosD ops env ctx j trees->Result ctx j trees.
Proof.
  intros ops env ctx j trees deriv;induction deriv;cbn[Result]in *.
  - intros;constructor.
  - exact IHderiv.
  - intros;constructor.
  - intros;constructor.
  - intro stack;apply node;[exact stack|exact stack|apply IHderiv;[exact stack|apply args;exact H7]].
  - intro stack;apply node;[exact stack|apply empty|apply IHderiv;[apply empty|apply args;exact H7]].
  - intros stack scoped;apply IHderiv;apply group;assumption.
  - intros;constructor.
  - intro stack;apply append;[exact(IHderiv1 stack)|exact(IHderiv2 stack)].
  - intros;constructor.
  - intro stack;apply append;[exact(IHderiv1 stack)|exact(IHderiv2 stack)].
  - apply node;[apply empty|apply empty|apply IHderiv;[apply empty|apply args;exact H2]].
Qed.
End NestedProgressiveScopes.
Print Assumptions NestedProgressiveScopes.derived.
