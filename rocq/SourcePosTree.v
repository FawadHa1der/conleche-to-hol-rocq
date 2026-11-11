(** The actual positivity forest and its height ordering. Node numbers
    are positions in this forest, with zero reserved for the own block.
    A child's depth is strictly larger even at a cached occurrence whose
    frame stack need not extend its parent's stack. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockPositivity NestedPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePosTree.
Import BlockPositivity NestedPositivity.
Definition occurrence t:=match t with node occ _ _ _ _=>occ end.
Definition ancestor t:=match t with node _ anc _ _ _=>anc end.
Definition key t:=match t with node _ _ key _ _=>key end.
Definition group t:=match t with node _ _ _ grp _=>grp end.
Definition children t:=match t with node _ _ _ _ kids=>kids end.
Definition defaultTree:=node[][](mkNestKey NAnon[][])[][].
Fixpoint height t:=match t with node _ _ _ _ kids=>
  S(fold_right Nat.max 0(map height kids))end.
Fixpoint nodes t:=match t with node _ _ _ _ kids=>t::flat_map nodes kids end.
Definition forest ts:=flat_map nodes ts.
Lemma max_member:forall ns n,In n ns->n<=fold_right Nat.max 0 ns.
Proof.
  induction ns as[|a ns ih];intros n member;[contradiction|].
  destruct member as[<-|member];cbn;[apply Nat.le_max_l|].
  eapply Nat.le_trans;[exact(ih n member)|apply Nat.le_max_r].
Qed.
Lemma height_positive:forall t,0<height t.
Proof. intros[occ anc key grp kids];cbn[height];lia. Qed.
Lemma height_child:forall t k,In k(children t)->height k<height t.
Proof.
  intros[occ anc key grp kids]k member;cbn[children height]in *.
  pose proof(max_member(map height kids)(height k)(in_map height kids k member));lia.
Qed.
Lemma nodes_unfold:forall t,nodes t=t::forest(children t).
Proof. intros[occ anc key grp kids];reflexivity. Qed.
Lemma in_forest:forall ts t,In t(forest ts)<->exists r,In r ts /\In t(nodes r).
Proof. intros ts t;apply in_flat_map. Qed.
Lemma root_in:forall ts t,In t ts->In t(forest ts).
Proof. intros ts t member;apply in_forest;exists t;split;[exact member|rewrite nodes_unfold;left;reflexivity]. Qed.
Lemma nodes_child_bounded:forall n r,height r<=n->forall t k,
  In t(nodes r)->In k(children t)->In k(nodes r).
Proof.
  induction n as[|n ih];intros r bound t k member child.
  - pose proof(height_positive r);lia.
  - rewrite nodes_unfold in member|-*;destruct member as[<-|member].
    + right;apply root_in;exact child.
    + apply in_forest in member as[r'[root within]].
      right;apply in_forest;exists r';split;[exact root|].
      eapply ih;[pose proof(height_child r r' root);lia|exact within|exact child].
Qed.
Theorem forest_child:forall ts t k,In t(forest ts)->In k(children t)->In k(forest ts).
Proof.
  intros ts t k member child;apply in_forest in member as[r[root within]].
  apply in_forest;exists r;split;[exact root|].
  exact(nodes_child_bounded(height r)r(Nat.le_refl _)t k within child).
Qed.
Inductive Reached(ts:list PosTree):PosTree->Prop:=
  |reached_root:forall t,In t ts->Reached ts t
  |reached_child:forall t k,Reached ts t->In k(children t)->Reached ts k.
Theorem reached_in:forall ts t,Reached ts t->In t(forest ts).
Proof. intros ts t reached;induction reached;[apply root_in|eapply forest_child];eassumption. Qed.
Definition depthBound ns:=fold_right Nat.max 0(map height ns)+2.
Definition depth ns b:=match b with 0=>0|S i=>depthBound ns-height(nth i ns defaultTree)end.
Lemma height_bound:forall ns t,In t ns->height t+2<=depthBound ns.
Proof.
  intros ns t member;unfold depthBound;pose proof(max_member(map height ns)(height t)(in_map height ns t member));lia.
Qed.
Theorem depth_bounded:forall ns b,b<S(length ns)->depth ns b<depthBound ns.
Proof.
  intros ns[|i]bound;cbn[depth];[unfold depthBound;lia|].
  assert(member:In(nth i ns defaultTree)ns)by(apply nth_In;simpl in bound;lia).
  pose proof(height_bound ns(nth i ns defaultTree)member).
  pose proof(height_positive(nth i ns defaultTree));lia.
Qed.
Theorem root_shallower:forall ns i,i<length ns->depth ns 0<depth ns(S i).
Proof.
  intros ns i bound;cbn[depth].
  assert(member:In(nth i ns defaultTree)ns)by(apply nth_In;exact bound).
  pose proof(height_bound ns(nth i ns defaultTree)member);lia.
Qed.
Theorem child_deeper:forall ns i j,i<length ns->j<length ns->
  In(nth j ns defaultTree)(children(nth i ns defaultTree))->depth ns(S i)<depth ns(S j).
Proof.
  intros ns i j ib jb child;cbn[depth].
  pose proof(height_child _ _ child).
  assert(member:In(nth i ns defaultTree)ns)by(apply nth_In;exact ib).
  pose proof(height_bound ns(nth i ns defaultTree)member);lia.
Qed.
End SourcePosTree.
Print Assumptions SourcePosTree.child_deeper.
Print Assumptions SourcePosTree.reached_in.
