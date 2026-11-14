(** The serial index's exact IdxBelow invariant and lookup behavior under
    pushes, used by the parallel commit's worker-view agreement proof. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIndexBelow.
Definition Below fe:=SourceIndex.ovl fe=[]/\forall n c ci,SourceIndex.getIndex(SourceIndex.index fe)n=Some(c,ci)->c<SourceIndex.visibleBelow fe.
Theorem initial:Below(SourceIndex.make Env_empty).
Proof. split;[reflexivity|intros n c ci H;discriminate]. Qed.
Theorem push fe ci:Below fe->Below(SourceIndex.push fe ci).
Proof.
 intros[Overlay Bounded];split;[exact Overlay|].
 intros n c x Found;cbn[SourceIndex.push SourceIndex.index SourceIndex.getIndex]in Found.
 cbn[SourceIndex.push SourceIndex.visibleBelow].
 destruct(Name_eqb(ci_name ci)n);[injection Found;intros;subst;lia|specialize(Bounded n c x Found);lia].
Qed.
Theorem table fe t:Below fe->Below(SourceIndex.pushTable fe t).
Proof. trivial. Qed.
Theorem tables ts:forall fe,Below fe->Below(SourceIndex.pushTables ts fe).
Proof. induction ts;intros fe H;[exact H|apply IHts;apply table;exact H]. Qed.
Theorem find_push fe ci:Below fe->forall n,
 SourceIndex.find(SourceIndex.push fe ci)n=if Name_eqb(ci_name ci)n then Some ci else SourceIndex.find fe n.
Proof.
 intros[Overlay Bounded]n;unfold SourceIndex.find,SourceIndex.indexedFind;cbn[SourceIndex.push SourceIndex.ovl SourceIndex.index SourceIndex.visibleBelow].
 rewrite Overlay;cbn[SourceIndex.getIndex].
 destruct(Name_eqb(ci_name ci)n).
 - assert(Inside:(SourceIndex.visibleBelow fe<?S(SourceIndex.visibleBelow fe))=true)by(apply Nat.ltb_lt;lia);rewrite Inside;reflexivity.
 - destruct(SourceIndex.getIndex(SourceIndex.index fe)n)as[[c x]|]eqn:Found;[|reflexivity].
   specialize(Bounded n c x Found).
   assert(Old:(c<?SourceIndex.visibleBelow fe)=true)by(apply Nat.ltb_lt;exact Bounded).
   assert(New:(c<?S(SourceIndex.visibleBelow fe))=true)by(apply Nat.ltb_lt;lia).
   rewrite Old,New;reflexivity.
Qed.
End SourceIndexBelow.
Print Assumptions SourceIndexBelow.find_push.
