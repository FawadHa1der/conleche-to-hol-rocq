(** Exact membership and order of the pinned recursive insertion. Rotation
    sequences are obtained from the implementations' checked size bounds. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTreeCore SourceTreeOrder SourceTreeInsert
 SourceTreeBalanceLeftCorrect SourceTreeBalanceRight.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceTreeInsertContents.
Module I:=SourceTreeInsert.
Module L:=SourceTreeBalanceLeftCorrect.
Module R:=SourceTreeBalanceRight.
Theorem member t:Balanced t->forall key out,I.insert key t=Some out->
 forall x,In x(keys out)<->x=key \/ In x(keys t).
Proof.
 intro Balance;induction Balance as[|n k l r Left IHLeft Right IHRight Root Size];intros key out Run x.
 - cbn[I.insert]in Run;injection Run as Equal;subst out;cbn[keys In app];intuition congruence.
 - cbn[I.insert]in Run;destruct(Nat.compare key k)eqn:Compare.
   + apply Nat.compare_eq_iff in Compare;subst key;injection Run as Equal;subst out.
     cbn[keys];rewrite !in_app_iff;cbn[In];intuition congruence.
   + destruct(I.complete l Left key)as[next[Call[Good[Low High]]]];rewrite Call in Run.
     destruct(L.complete false k next r Good Right(I.pre(size l)(size next)(size r)Root Low High))as[value[Step[Valid[Metadata Keys]]]].
     rewrite Step in Run;injection Run as Equal;subst out;rewrite Keys;cbn[keys];rewrite !in_app_iff.
     rewrite(IHLeft key next Call x);cbn[In];tauto.
   + destruct(I.complete r Right key)as[next[Call[Good[Low High]]]];rewrite Call in Run.
     assert(Symmetric:RootBalance(size r)(size l))by(unfold RootBalance in *;lia).
     destruct(R.complete false k l next Left Good(I.pre(size r)(size next)(size l)Symmetric Low High))as[value[Step[Valid[Metadata Keys]]]].
     rewrite Step in Run;injection Run as Equal;subst out;rewrite Keys;cbn[keys];rewrite !in_app_iff;cbn[In].
     rewrite(IHRight key next Call x);tauto.
Qed.
Lemma bounds t key out (P:nat->Prop):Balanced t->I.insert key t=Some out->
 P key->Forall P(keys t)->Forall P(keys out).
Proof.
 intros Balance Run New Old;rewrite Forall_forall in *;intros x Found.
 apply(member t Balance key out Run x)in Found;destruct Found as[->|Found];[exact New|apply Old;exact Found].
Qed.
Theorem ordered t:Balanced t->Ordered t->forall key out,I.insert key t=Some out->Ordered out.
Proof.
 intro Balance;induction Balance as[|n k l r Left IHLeft Right IHRight Root Size];intros Order key out Run.
 - cbn[I.insert]in Run;injection Run as Equal;subst out;repeat constructor.
 - inversion Order as[|sz value ll rr LeftOrder RightOrder Below Above];subst sz value ll rr.
   cbn[I.insert]in Run;destruct(Nat.compare key k)eqn:Compare.
   + apply Nat.compare_eq_iff in Compare;subst key;injection Run as Equal;subst out;exact Order.
   + destruct(I.complete l Left key)as[next[Call[Good[Low High]]]];rewrite Call in Run.
     destruct(L.complete false k next r Good Right(I.pre(size l)(size next)(size r)Root Low High))as[value[Step[Valid[Metadata Keys]]]].
     rewrite Step in Run;injection Run as Equal;subst out.
     apply(SourceTreeOrder.transport(Inner 0 k next r)value);[cbn[keys];symmetry;exact Keys|].
     constructor;[eapply IHLeft;eassumption|exact RightOrder| |exact Above].
     eapply bounds;[exact Left|exact Call|apply Nat.compare_lt_iff;exact Compare|exact Below].
   + destruct(I.complete r Right key)as[next[Call[Good[Low High]]]];rewrite Call in Run.
     assert(Symmetric:RootBalance(size r)(size l))by(unfold RootBalance in *;lia).
     destruct(R.complete false k l next Left Good(I.pre(size r)(size next)(size l)Symmetric Low High))as[value[Step[Valid[Metadata Keys]]]].
     rewrite Step in Run;injection Run as Equal;subst out.
     apply(SourceTreeOrder.transport(Inner 0 k l next)value);[cbn[keys];symmetry;exact Keys|].
     constructor;[exact LeftOrder|eapply IHRight;eassumption|exact Below|].
     eapply bounds;[exact Right|exact Call|apply Nat.compare_gt_iff;exact Compare|exact Above].
Qed.
Theorem set_contents t key out:Balanced t->Ordered t->I.insertIfNew key t=Some out->
 Ordered out /\ forall x,In x(keys out)<->x=key \/ In x(keys t).
Proof.
 intros Balance Order Run;unfold I.insertIfNew in Run;destruct(contains key t)eqn:Found.
 - injection Run as Equal;subst out;split;[exact Order|intro x;split;[tauto|]].
   intros[->|Old];[apply contains_sound;exact Found|exact Old].
 - split;[eapply ordered;eassumption|intro x;eapply member;eassumption].
Qed.
End SourceTreeInsertContents.
Print Assumptions SourceTreeInsertContents.set_contents.
