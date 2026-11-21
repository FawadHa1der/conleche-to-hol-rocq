(** Search ordering and exact key removal for the source's balanced erase.
    The selected comparison branch and subtree bounds exclude collateral
    removal from the opposite subtree. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTreeCore SourceTreeOrder SourceTreeViews
 SourceTreeGlue SourceTreeErase SourceTreeBalanceLeft SourceTreeBalanceLeftCorrect SourceTreeBalanceRight.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceTreeEraseContents.
Module E:=SourceTreeErase.
Module V:=SourceTreeViews.
Module G:=SourceTreeGlue.
Module L:=SourceTreeBalanceLeft.
Module LC:=SourceTreeBalanceLeftCorrect.
Module R:=SourceTreeBalanceRight.
Lemma restricted key before after (P:nat->Prop):
 (forall x,In x after<->x<>key /\ In x before)->Forall P before->Forall P after.
Proof.
 intros Members Old;rewrite Forall_forall in *;intros x Found;apply Members in Found;apply Old;tauto.
Qed.
Theorem complete t:Balanced t->Ordered t->forall key out,E.run key t=Some out->
 Ordered out /\ forall x,In x(keys out)<->x<>key /\ In x(keys t).
Proof.
 intro Balance;induction Balance as[|n k l r Left IHLeft Right IHRight Root Size];intros Order key out Run.
 - cbn[E.run]in Run;injection Run as Equal;subst out;split;[constructor|intro x;cbn[keys In];tauto].
 - inversion Order as[|sz value ll rr LeftOrder RightOrder Below Above];subst sz value ll rr.
   cbn[E.run]in Run;destruct(Nat.compare key k)eqn:Compare.
   + apply Nat.compare_eq_iff in Compare;subst key.
     destruct(G.complete l r Left Right Root)as[value[Call[Good[Metadata Keys]]]].
     rewrite Call in Run;injection Run as Equal;subst out;split.
     * apply SourceTreeOrder.structured;rewrite Keys;apply(proj2(SourceTreeOrder.append(keys l)(keys r))).
       split;[apply SourceTreeOrder.flattened;exact LeftOrder|split;[apply SourceTreeOrder.flattened;exact RightOrder|]].
       eapply Forall_impl;[|exact Below];intros x Before;eapply Forall_impl;[|exact Above].
       intros y After;exact(Nat.lt_trans x k y Before After).
     * intro x;rewrite Keys;cbn[keys];rewrite !in_app_iff;cbn[In].
       rewrite Forall_forall in Below,Above;specialize(Below x);specialize(Above x);intuition(subst;lia).
   + destruct(E.complete l Left key)as[next[Call[Good[Low High]]]];rewrite Call in Run.
     assert(Pre:L.ErasePre(size r)(size next))by(apply(V.erase_pre(size r)(size l)(size next));unfold RootBalance in *;lia).
     destruct(R.complete true k next r Good Right Pre)as[value[Step[Valid[Metadata Keys]]]].
     rewrite Step in Run;injection Run as Equal;subst out.
     destruct(IHLeft LeftOrder key next Call)as[NextOrder NextMembers];split.
     * apply(SourceTreeOrder.transport(Inner 0 k next r)value);[cbn[keys];symmetry;exact Keys|].
       constructor;[exact NextOrder|exact RightOrder|eapply restricted;[exact NextMembers|exact Below]|exact Above].
     * intro x;rewrite Keys;cbn[keys];rewrite !in_app_iff;cbn[In];rewrite NextMembers.
       apply Nat.compare_lt_iff in Compare;rewrite Forall_forall in Above;specialize(Above x);intuition(subst;lia).
   + destruct(E.complete r Right key)as[next[Call[Good[Low High]]]];rewrite Call in Run.
     assert(Pre:L.ErasePre(size l)(size next))by(apply(V.erase_pre(size l)(size r)(size next));unfold RootBalance in *;lia).
     destruct(LC.complete true k l next Left Good Pre)as[value[Step[Valid[Metadata Keys]]]].
     rewrite Step in Run;injection Run as Equal;subst out.
     destruct(IHRight RightOrder key next Call)as[NextOrder NextMembers];split.
     * apply(SourceTreeOrder.transport(Inner 0 k l next)value);[cbn[keys];symmetry;exact Keys|].
       constructor;[exact LeftOrder|exact NextOrder|exact Below|eapply restricted;[exact NextMembers|exact Above]].
     * intro x;rewrite Keys;cbn[keys];rewrite !in_app_iff;cbn[In];rewrite NextMembers.
       apply Nat.compare_gt_iff in Compare;rewrite Forall_forall in Below;specialize(Below x);intuition(subst;lia).
Qed.
End SourceTreeEraseContents.
Print Assumptions SourceTreeEraseContents.complete.
