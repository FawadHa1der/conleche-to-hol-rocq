(** Bounds carried by the typed member view. A field's key position cannot
    precede the original cursor, and its value starts strictly after that key. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorKey ScanCursorValue
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget.
Import ListNotations ScanTypes AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceMemberBounds.
Lemma quote_field_bounds b i want position key value:quoteView b i want=MemberField position key value ->
 position=i /\ i<value /\ value<=length b.
Proof.
 unfold quoteView;destruct(negb want);[discriminate|].
 destruct(ScanCursorKey.keyEnd b(i+1)=?0)eqn:End;[discriminate|].
 destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i)eqn:Value;[discriminate|].
 intro View;inversion View;subst position key value;apply Nat.eqb_neq in End,Value.
 destruct(ScanCursorKey.keyEnd_bounds b(i+1)End)as[First Last].
 pose proof(ScanCursorValue.bounds b i(ScanCursorKey.keyEnd b(i+1))ltac:(lia)Last Value);auto.
Qed.
Lemma next_field_bounds b i want position key value:
 viewNext b i want=ViewDone(MemberField position key value) ->position=i /\ i<value /\ value<=length b.
Proof.
 unfold viewNext;destruct(i<?length b);[|discriminate].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[discriminate|].
 destruct(ScanCursor.byteAt b i=?125);[discriminate|].
 destruct(ScanCursor.byteAt b i=?44);[destruct want;discriminate|].
 destruct(ScanCursor.byteAt b i=?34);[|discriminate].
 intro View;injection View;apply quote_field_bounds.
Qed.
Lemma fuel_field_bounds fuel b i want position key value remaining:
 viewFuel fuel b i want=Some(MemberField position key value,remaining) ->
 i<=position /\ position<value /\ value<=length b.
Proof.
 revert i want;induction fuel as[|fuel IH];intros i want Run;[discriminate|].
 cbn[viewFuel]in Run;destruct(viewNext b i want)as[view|next want']eqn:Step.
 - inversion Run;subst;destruct(next_field_bounds b i want position key value Step);lia.
 - destruct(IH next want' Run)as[Position[Value Bound]].
   destruct(next_more b i want next want' Step)as[Next Inside];subst;lia.
Qed.
Theorem member_field_bounds b i want position key value:
 memberView b i want=MemberField position key value ->i<=position /\ position<value /\ value<=length b.
Proof.
 intro View;destruct(member_view_run b i want)as[remaining Run];rewrite View in Run;
 eapply fuel_field_bounds;exact Run.
Qed.
Theorem member_close_bounds b i want position trailing:
 memberView b i want=MemberClose position trailing ->i<=position /\ position<length b.
Proof.
 intro View;destruct(member_view_run b i want)as[remaining Run];rewrite View in Run.
 destruct(fuel_budget _ _ _ _ _ _ Run)as[_ Position];specialize(Position position eq_refl);lia.
Qed.
End AguaLFrontSourceMemberBounds.
Print Assumptions AguaLFrontSourceMemberBounds.member_field_bounds.
