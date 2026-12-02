(** Structural bounds on all slot-thunk reads in a residual program.
    Both branches of every continuation are included, so the certificate
    constrains the actual execution without predicting its answers. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePromiseSlotProgram.
Unset Implicit Arguments.
Module SourcePromiseSlotBounds.
Fixpoint Bounded A bound(program:SourcePromiseSlotProgram.Program A):Prop:=match program with
 |SourcePromiseSlotProgram.ret _ _=>True
 |SourcePromiseSlotProgram.read _ key next=>key<bound /\ forall answer,Bounded A bound(next answer)end.
Theorem bind A B bound program next:
 Bounded A bound program->(forall value,Bounded B bound(next value))->Bounded B bound(SourcePromiseSlotProgram.bind A B program next).
Proof.
 induction program as[value|key following IH];intros Bound Next;cbn[SourcePromiseSlotProgram.bind Bounded]in *.
 - apply Next.
 - destruct Bound as[Inside Rest];split;[exact Inside|intro answer;apply IH;[apply Rest|exact Next]].
Qed.
End SourcePromiseSlotBounds.
