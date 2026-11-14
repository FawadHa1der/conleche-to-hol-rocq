(** Source checkLoop's exact pure value control; heartbeat and timing are
    discarded observations, while the fresh pending check and errors remain. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax CachedPending CachedRecordEvidence.
Import ListNotations.
Unset Implicit Arguments.
Module CachedCheckLoop.
Local Opaque CachedPending.fresh.
Definition run mode fe pcs k:=CachedPending.walk mode fe(skipn k pcs).
Lemma suffix A(xs:list A)k x:nth_error xs k=Some x->skipn k xs=x::skipn(S k)xs.
Proof. revert xs;induction k;intros[|a xs]Found;cbn in Found|-*;try discriminate;[injection Found;intro;subst;reflexivity|apply IHk;exact Found]. Qed.
Theorem source mode fe pcs k:run mode fe pcs k=
 match nth_error pcs k with
 |None=>inr tt|Some pc=>match CachedPending.fresh mode fe pc with inl err=>inl err|inr _=>run mode fe pcs(S k)end end.
Proof.
 unfold run;destruct(nth_error pcs k)as[pc|]eqn:Found.
 - rewrite(suffix _ pcs k pc Found);reflexivity.
 - apply nth_error_None in Found;rewrite skipn_all2 by exact Found;reflexivity.
Qed.
Theorem accepted mode fe pcs k:(forall j,j<k->CachedRecordEvidence.GroupChecked mode fe pcs j)->
 run mode fe pcs k=inr tt->CachedPending.walk mode fe pcs=inr tt.
Proof.
 intros Before After;apply CachedPending.walk_success.
 apply CachedPending.walk_success in After.
 apply Forall_forall;intros pc Member;apply In_nth_error in Member as[j Found].
 destruct(Nat.lt_ge_cases j k)as[Earlier|Later].
 - apply CachedPending.fresh_success;specialize(Before j Earlier);unfold CachedRecordEvidence.GroupChecked in Before;rewrite Found in Before;exact Before.
 - apply Forall_forall with(x:=pc)in After;[exact After|].
   apply nth_error_In with(n:=j-k);rewrite nth_error_skipn;replace(k+(j-k))with j by lia;exact Found.
Qed.
Theorem initial mode fe pcs:run mode fe pcs 0=CachedPending.walk mode fe pcs.
Proof. reflexivity. Qed.
End CachedCheckLoop.
Print Assumptions CachedCheckLoop.source.
Print Assumptions CachedCheckLoop.accepted.
