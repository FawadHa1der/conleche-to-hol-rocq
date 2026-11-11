(** The source's finite parent-pointer lookup finds the owner of every
    ancestor-stack hole. The owner is a shallower actual listed node,
    whose whole group and ancestor stack form a suffix of this stack. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv SourcePosTree SourceNodeRuns SourceNodeChildren.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeOwners.
Import BlockInstallation BlockPositivity NestedPositivity.
Definition entry ns b:=nth(b-1)ns SourcePosTree.defaultTree.
Definition ParentPtrs ns(par:nat->nat):Prop:=
  (forall b,0<b->b<=length ns->SourcePosTree.occurrence(entry ns b)<>[]->
    0<par b /\par b<b /\In(entry ns b)(SourcePosTree.children(entry ns(par b)))) /\
  (forall b,0<b->b<=length ns->forall child,In child(SourcePosTree.children(entry ns b))->
    exists b',0<b' /\b'<=length ns /\entry ns b'=child /\par b'=b).
Fixpoint ownerFuel ns(par:nat->nat)fuel b i:=match fuel with
  |0=>0
  |S fuel=>if(i<?length(SourcePosTree.ancestor(entry ns(par b))))&&(par b<?b)
    then ownerFuel ns par fuel(par b)i else par b end.
Definition owner ns par b i:=ownerFuel ns par(S b)b i.
Theorem fuel:forall ns par f f' b i,b<f->b<f'->ownerFuel ns par f b i=ownerFuel ns par f' b i.
Proof.
  intros ns par f;induction f as[|f IH];intros[|f']b i small small';try lia.
  cbn[ownerFuel];destruct((i<?length(SourcePosTree.ancestor(entry ns(par b))))&&(par b<?b))eqn:test;[|reflexivity].
  apply andb_true_iff in test as[_ lower];apply Nat.ltb_lt in lower;apply IH;lia.
Qed.
Lemma entry_in:forall ns b,0<b->b<=length ns->In(entry ns b)ns.
Proof. intros ns b positive bound;apply nth_In;lia. Qed.
Definition group ctx t:=grpNews(keyLevels(SourcePosTree.key t))(keyArgs(SourcePosTree.key t))
  (hiAt ctx(length(SourcePosTree.ancestor t)))(SourcePosTree.group t).
Section Owners.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx)(ns:list PosTree)(par:nat->nat).
Hypothesis runs:Forall(SourceNodeRuns.Runs ops env ctx)ns.
Hypothesis parents:ParentPtrs ns par.
Theorem found:forall f b,b<=f->0<b->b<=length ns->forall i h,
  nth_error(rev(SourcePosTree.ancestor(entry ns b)))i=Some h->
  let o:=ownerFuel ns par f b i in
  0<o /\o<=length ns /\In h(group ctx(entry ns o)) /\
  SourcePosTree.height(entry ns b)<SourcePosTree.height(entry ns o) /\
  length(SourcePosTree.ancestor(entry ns o))<=i /\
  exists extra,SourcePosTree.ancestor(entry ns b)=extra++rev(group ctx(entry ns o))++SourcePosTree.ancestor(entry ns o).
Proof.
  induction f as[|f IH];intros b fuelbound positive bound i h hole;[lia|].
  pose proof(proj1(Forall_forall _ _)runs(entry ns b)(entry_in ns b positive bound))as run.
  assert(nonempty:SourcePosTree.ancestor(entry ns b)<>[]).
  { intro empty;rewrite empty in hole;destruct i;discriminate. }
  assert(reset:SourcePosTree.ancestor(entry ns b)=SourcePosTree.occurrence(entry ns b)).
  { destruct(proj1(proj2(proj2 run)))as[same|empty];[exact same|contradiction]. }
  destruct(proj1 parents b positive bound ltac:(rewrite <-reset;exact nonempty))as[parentpositive[earlier child]].
  assert(parentbound:par b<=length ns)by lia.
  pose proof(proj1(Forall_forall _ _)runs(entry ns(par b))(entry_in ns(par b)parentpositive parentbound))as parentrun.
  pose proof(SourceNodeChildren.checked ops env ctx(entry ns(par b))parentrun)as children.
  pose proof(proj1(Forall_forall _ _)children(entry ns b)child)as stack.
  change(SourcePosTree.occurrence(entry ns b)=rev(group ctx(entry ns(par b)))++SourcePosTree.ancestor(entry ns(par b)))in stack.
  rewrite <-reset in stack.
  pose proof(SourcePosTree.height_child(entry ns(par b))(entry ns b)child)as shorter.
  rewrite stack,rev_app_distr,rev_involutive in hole.
  cbn[ownerFuel].
  destruct(i<?length(SourcePosTree.ancestor(entry ns(par b))))eqn:inside.
  - apply Nat.ltb_lt in inside.
    assert(before:(par b<?b)=true)by(apply Nat.ltb_lt;exact earlier);rewrite before;cbn[andb].
    rewrite nth_error_app1 in hole by(rewrite length_rev;exact inside).
    destruct(IH(par b)ltac:(lia)parentpositive parentbound i h hole)as[a[c[d[e[g[extra suffix]]]]]].
    split;[exact a|split;[exact c|split;[exact d|split;[lia|split;[exact g|]]]]].
    exists(rev(group ctx(entry ns(par b)))++extra);rewrite stack,suffix,app_assoc;reflexivity.
  - apply Nat.ltb_ge in inside;cbn[andb].
    rewrite nth_error_app2 in hole by(rewrite length_rev;exact inside).
    split;[exact parentpositive|split;[exact parentbound|split]].
    + apply nth_error_In in hole;exact hole.
    + split;[exact shorter|split;[exact inside|exists[];exact stack]].
Qed.
End Owners.
End SourceNodeOwners.
Print Assumptions SourceNodeOwners.found.
