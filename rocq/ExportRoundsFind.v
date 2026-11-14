(** The actual finished-run binary search returns the final eligible run,
    retaining the source fallback to lo when no first index is small enough. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsRuns.
Import ListNotations ExportRoundsRuns.
Unset Implicit Arguments.
Module ExportRoundsFind.
Definition Ordered rs:=forall a b,a<=b->b<length rs->first(nth a rs default)<=first(nth b rs default).
Definition Choice rs j lo hi c:=lo<=c<hi/\(lo<c->first(nth c rs default)<=j)/\
 forall k,lo<=k<hi->first(nth k rs default)<=j->k<=c.
Theorem fuel fuel:forall rs j lo hi,Ordered rs->lo<hi->hi<=length rs->hi-lo<=fuel->
 Choice rs j lo hi(findFuel fuel rs j lo hi).
Proof.
 induction fuel as[|fuel IH];intros rs j lo hi Order Range Length Enough;[lia|];cbn[findFuel].
 destruct(S lo<?hi)eqn:Advance.
 - apply Nat.ltb_lt in Advance;pose proof(midpoint lo hi Advance)as Middle.
   remember((lo+hi)/2)as mid;destruct(first(nth mid rs default)<=?j)eqn:Here.
   + apply Nat.leb_le in Here.
     destruct(IH rs j mid hi Order ltac:(lia)Length ltac:(lia))as[Bound[Good Last]].
     unfold Choice;split;[lia|split].
     * intro Positive;destruct(Nat.eq_dec mid(findFuel fuel rs j mid hi));[rewrite <-e;exact Here|apply Good;lia].
     * intros k InRange Eligible;destruct(Nat.lt_ge_cases k mid);[lia|apply Last;[lia|exact Eligible]].
   + apply Nat.leb_gt in Here.
     destruct(IH rs j lo mid Order ltac:(lia)ltac:(lia)ltac:(lia))as[Bound[Good Last]].
     unfold Choice;split;[lia|split;[exact Good|]].
     intros k InRange Eligible;destruct(Nat.lt_ge_cases k mid);[apply Last;[lia|exact Eligible]|].
     pose proof(Order mid k ltac:(lia)ltac:(lia));lia.
 - apply Nat.ltb_ge in Advance;unfold Choice;split;[lia|split;[intro;lia|intros;lia]].
Qed.
Theorem correct rs j lo hi:Ordered rs->lo<hi->hi<=length rs->Choice rs j lo hi(runFind rs j lo hi).
Proof. intros;apply fuel;auto;lia. Qed.
End ExportRoundsFind.
Print Assumptions ExportRoundsFind.correct.
