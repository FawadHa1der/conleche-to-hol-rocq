(** PosAnn.lean: preorder enumeration retains parent positions for each
    occurrence, including repeated identical trees. Erasing the parent
    annotations gives exactly the existing source node list. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockPositivity NestedPosDeriv SourcePosTree.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeEnumeration.
Import NestedPositivity.
Fixpoint ann(t:PosTree)(par off:nat):list(PosTree*nat):=
  match t with node occ anc key grp kids=>(t,par)::
    ((fix forest(ts:list PosTree)(atOffset:nat):list(PosTree*nat):=match ts with
      |[]=>[]|u::us=>ann u(S off)atOffset++forest us(atOffset+length(SourcePosTree.nodes u))end)kids(S off))end.
Fixpoint annF(par off:nat)(ts:list PosTree):list(PosTree*nat):=match ts with
  |[]=>[]|t::ts=>ann t par off++annF par(off+length(SourcePosTree.nodes t))ts end.
Lemma forest_fix:forall par ts off,annF par off ts=
  ((fix forest(ts:list PosTree)(atOffset:nat):list(PosTree*nat):=match ts with
    |[]=>[]|u::us=>ann u par atOffset++forest us(atOffset+length(SourcePosTree.nodes u))end)ts off).
Proof. intros par ts;induction ts;intro off;cbn[annF];[reflexivity|rewrite IHts;reflexivity]. Qed.
Lemma ann_unfold:forall t par off,ann t par off=(t,par)::annF(S off)(S off)(SourcePosTree.children t).
Proof. intros[occ anc key grp kids]par off;rewrite forest_fix;reflexivity. Qed.
Lemma forest_first:forall ts,
  (forall t,In t ts->forall par off,map fst(ann t par off)=SourcePosTree.nodes t)->
  forall par off,map fst(annF par off ts)=SourcePosTree.forest ts.
Proof.
  induction ts as[|t ts IH];intros trees par off;[reflexivity|].
  cbn[annF];rewrite map_app,(trees t(or_introl eq_refl)),IH.
  - reflexivity.
  - intros u inside;apply trees;right;exact inside.
Qed.
Theorem first_bounded:forall n t,SourcePosTree.height t<=n->forall par off,
  map fst(ann t par off)=SourcePosTree.nodes t.
Proof.
  induction n as[|n IH];intros t bound par off;[pose proof(SourcePosTree.height_positive t);lia|].
  rewrite ann_unfold,SourcePosTree.nodes_unfold;cbn[map fst];f_equal;apply forest_first.
  intros u inside p o;apply IH;pose proof(SourcePosTree.height_child t u inside);lia.
Qed.
Theorem first:forall t par off,map fst(ann t par off)=SourcePosTree.nodes t.
Proof. intros;apply(first_bounded(SourcePosTree.height t)t(Nat.le_refl _)). Qed.
Theorem forest:forall par off ts,map fst(annF par off ts)=SourcePosTree.forest ts.
Proof. intros;apply forest_first;intros;apply first. Qed.
Theorem size:forall t par off,length(ann t par off)=length(SourcePosTree.nodes t).
Proof. intros;rewrite <-(first t par off),length_map;reflexivity. Qed.
Theorem root:forall ts par off t,In t ts->exists q,nth_error(annF par off ts)q=Some(t,par).
Proof.
  induction ts as[|u ts IH];intros par off t inside;[contradiction|].
  cbn[annF];destruct inside as[<-|inside].
  - exists 0;rewrite ann_unfold;reflexivity.
  - destruct(IH par(off+length(SourcePosTree.nodes u))t inside)as[q found].
    exists(length(ann u par off)+q);rewrite nth_error_app2 by lia.
    replace(length(ann u par off)+q-length(ann u par off))with q by lia;exact found.
Qed.
Definition ParentOk par off roots(entries:list(PosTree*nat)):=forall q u p,nth_error entries q=Some(u,p)->
  (p=par/\In u roots)\/(off<p/\p<=off+q/\exists e,nth_error entries(p-1-off)=Some e/\In u(SourcePosTree.children(fst e))).
Definition ChildrenOk off(entries:list(PosTree*nat)):=forall q u p,nth_error entries q=Some(u,p)->
  forall child,In child(SourcePosTree.children u)->exists q',nth_error entries q'=Some(child,off+q+1).
End SourceNodeEnumeration.
Print Assumptions SourceNodeEnumeration.forest.
Print Assumptions SourceNodeEnumeration.root.
