(** Any finite prefix of actual cursor claims partitions one initial
    interval without overlap. Reaching n takes at most n claims, even
    with the source's saturated empty claims after the end. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceSchedulerCursorCalls.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCursorPartition.
Module C:=SourceSchedulerCursorCalls.
Fixpoint finish n fuel cursor:=match fuel with 0=>cursor|S fuel=>finish n fuel(C.next n cursor)end.
Fixpoint records n fuel cursor:=match fuel with
 |0=>[]|S fuel=>seq cursor(C.next n cursor-cursor)++records n fuel(C.next n cursor)end.
Theorem bounds n fuel:forall cursor,cursor<=n->cursor<=finish n fuel cursor /\ finish n fuel cursor<=n.
Proof.
 induction fuel;intros cursor Bound;[cbn[finish];lia|].
 destruct(C.bounds n cursor Bound)as[Lower Upper];destruct(IHfuel(C.next n cursor)Upper)as[Lower' Upper'];cbn[finish];lia.
Qed.
Theorem partition n fuel:forall cursor,cursor<=n->records n fuel cursor=seq cursor(finish n fuel cursor-cursor).
Proof.
 induction fuel;intros cursor Bound;[cbn[records finish];rewrite Nat.sub_diag;reflexivity|].
 destruct(C.bounds n cursor Bound)as[Lower Upper].
 cbn[records finish];rewrite(IHfuel(C.next n cursor)Upper).
 destruct(bounds n fuel(C.next n cursor)Upper)as[Later Final].
 replace(finish n fuel(C.next n cursor)-cursor)with
  ((C.next n cursor-cursor)+(finish n fuel(C.next n cursor)-C.next n cursor))by lia.
 rewrite seq_app;replace(cursor+(C.next n cursor-cursor))with(C.next n cursor)by lia;reflexivity.
Qed.
Theorem no_duplicate n fuel cursor:cursor<=n->NoDup(records n fuel cursor).
Proof. intro Bound;rewrite(partition n fuel cursor Bound);apply seq_NoDup. Qed.
Theorem ends n fuel:forall cursor,cursor<=n->n-cursor<=fuel->finish n fuel cursor=n.
Proof.
 induction fuel;intros cursor Bound Enough;[cbn[finish];lia|].
 cbn[finish];apply IHfuel;[exact(proj2(C.bounds n cursor Bound))|].
 destruct(Nat.eq_dec cursor n)as[->|Different];[rewrite C.saturated;lia|].
 pose proof(C.advances n cursor ltac:(lia));lia.
Qed.
Theorem covers n fuel:n<=fuel->records n fuel 0=seq 0 n.
Proof. intro Enough;rewrite(partition n fuel 0 ltac:(lia)),(ends n fuel 0 ltac:(lia)ltac:(lia)),Nat.sub_0_r;reflexivity. Qed.
End SourceSchedulerCursorPartition.
Print Assumptions SourceSchedulerCursorPartition.no_duplicate.
Print Assumptions SourceSchedulerCursorPartition.covers.
