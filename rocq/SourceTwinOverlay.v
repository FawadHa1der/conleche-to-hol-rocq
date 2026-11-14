(** Equal actual bounded views have equal read-only overlays. The bound
    invariant prevents an overlay from exposing a different future entry. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourceIndexTwin.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTwinOverlay.
Theorem find fe L:SourceIndexBelow.Below fe->forall n,
 SourceIndex.find(SourceIndex.overlay fe L)n=
 match find_const L n with Some ci=>Some ci|None=>SourceIndex.find fe n end.
Proof.
 intros[Empty Bound]n;unfold SourceIndex.find,SourceIndex.overlay;
 cbn[SourceIndex.ovl SourceIndex.indexedFind SourceIndex.index SourceIndex.visibleBelow];rewrite Empty,app_nil_r.
 destruct L as[|ci L];[reflexivity|].
 destruct(find_const(ci::L)n);[reflexivity|].
 unfold SourceIndex.indexedFind;cbn[SourceIndex.index].
 destruct(SourceIndex.getIndex(SourceIndex.index fe)n)as[[counter value]|]eqn:Found;[|reflexivity].
 specialize(Bound n counter value Found).
 assert(Old:(counter<?SourceIndex.visibleBelow fe)=true)by(apply Nat.ltb_lt;exact Bound).
 assert(New:(counter<?SourceIndex.visibleBelow fe+length(ci::L))=true)by(apply Nat.ltb_lt;cbn[length];lia).
 rewrite Old,New;reflexivity.
Qed.
Theorem read a b L:SourceIndexTwin.Twin a b->forall n,
 SourceIndex.find(SourceIndex.overlay a L)n=SourceIndex.find(SourceIndex.overlay b L)n.
Proof.
 intros Twin n;rewrite(find a L(SourceIndexTwin.below_left a b Twin)),
 (find b L(SourceIndexTwin.below_right a b Twin)),(SourceIndexTwin.find a b Twin);reflexivity.
Qed.
Theorem table a b L:SourceIndexTwin.Twin a b->forall n,
 SourceIndex.findTable(SourceIndex.overlay a L)n=SourceIndex.findTable(SourceIndex.overlay b L)n.
Proof.
 intros Twin n;unfold SourceIndex.findTable;rewrite(read a b L Twin).
 change((match SourceIndex.find(SourceIndex.overlay b L)n with Some _=>SourceIndex.rawTable a n|None=>None end)=
 (match SourceIndex.find(SourceIndex.overlay b L)n with Some _=>SourceIndex.rawTable b n|None=>None end)).
 rewrite(SourceIndexTwin.raw a b Twin);reflexivity.
Qed.
End SourceTwinOverlay.
Print Assumptions SourceTwinOverlay.read.
Print Assumptions SourceTwinOverlay.table.
