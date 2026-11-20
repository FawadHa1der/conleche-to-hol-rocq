(** The actual jobs<=1 checkLoop uses a growing record index and a fresh
    record check, returning at the first error. It has no shared claim
    counter or merged result table. Timing/heartbeat IO is a separate effect. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import CachedPending.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSerialCheckLoop.
Fixpoint loop mode fe pcs fuel k:option(CachedPending.Result unit):=match fuel with
 |0=>None|S fuel=>match nth_error pcs k with
   |None=>Some(inr tt)
   |Some pc=>match CachedPending.fresh mode fe pc with
     |inl error=>Some(inl error)|inr _=>loop mode fe pcs fuel(S k)end end end.
Lemma at_tail B(xs:list B):forall k x,nth_error xs k=Some x->skipn k xs=x::skipn(S k)xs.
Proof.
 induction xs as[|v xs IH];intros[|k]x At;try discriminate.
 - cbn[nth_error]in At;injection At;intro;subst x;reflexivity.
 - cbn[nth_error]in At;cbn[skipn];apply IH;exact At.
Qed.
Theorem complete mode fe pcs fuel:forall k,length pcs-k<fuel->loop mode fe pcs fuel k=Some(CachedPending.walk mode fe(skipn k pcs)).
Proof.
 induction fuel;intros k Bound;[lia|cbn[loop]].
 destruct(nth_error pcs k)as[pc|]eqn:At.
 - assert(Inside:k<length pcs)by(apply nth_error_Some;rewrite At;discriminate).
   rewrite(at_tail _ _ _ _ At);cbn[CachedPending.walk].
   destruct(CachedPending.fresh mode fe pc)as[error|[]];[reflexivity|apply IHfuel;lia].
 - apply nth_error_None in At;rewrite skipn_all2 by exact At;reflexivity.
Qed.
Definition run mode fe pcs:=loop mode fe pcs(S(length pcs))0.
Theorem exact mode fe pcs:run mode fe pcs=Some(CachedPending.walk mode fe pcs).
Proof. unfold run;rewrite complete by lia;reflexivity. Qed.
End SourceSerialCheckLoop.
Print Assumptions SourceSerialCheckLoop.exact.
