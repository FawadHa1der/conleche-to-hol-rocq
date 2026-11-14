(** A next_member prefix consumes one fuel unit for each inspected position.
    The budget equation connects a collapsed prefix to the remaining object
    parser, without assuming a successful record parse. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorKey ScanCursorValue ScanFastKey
 AguaLFrontSourceMemberView.
Import ListNotations ScanTypes AguaLFrontSourceMemberView.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceMemberBudget.
Definition viewPosition view := match view with
 |MemberBad=>None|MemberClose position _=>Some position|MemberField position _ _=>Some position end.
Lemma next_more b i want next want' : viewNext b i want=ViewMore next want' ->
 next=S i /\ i<length b.
Proof.
 unfold viewNext;destruct(i<?length b)eqn:Inside;[apply Nat.ltb_lt in Inside|discriminate].
 destruct(Scan.isWs(ScanCursor.byteAt b i)),(ScanCursor.byteAt b i=?125),
 (ScanCursor.byteAt b i=?44),want,(ScanCursor.byteAt b i=?34);
 intro Step;try discriminate;inversion Step;auto.
Qed.
Lemma next_position b i want view position : viewNext b i want=ViewDone view ->
 viewPosition view=Some position -> position=i /\ i<length b.
Proof.
 unfold viewNext;destruct(i<?length b)eqn:Inside;[apply Nat.ltb_lt in Inside|intros E;inversion E;subst view;discriminate].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[discriminate|].
 destruct(ScanCursor.byteAt b i=?125);[intros E;inversion E;subst view;cbn[viewPosition];intro P;inversion P;subst;auto|].
 destruct(ScanCursor.byteAt b i=?44);[destruct want;intros E;try discriminate;inversion E;subst view;discriminate|].
 destruct(ScanCursor.byteAt b i=?34);[|intros E;inversion E;subst view;discriminate].
 unfold quoteView;destruct(negb want),(ScanCursorKey.keyEnd b(i+1)=?0),
 (ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i);
 intros E;inversion E;subst view;cbn[viewPosition];intro P;try discriminate;inversion P;subst;auto.
Qed.
Lemma fuel_budget fuel b i want view remaining : viewFuel fuel b i want=Some(view,remaining) ->
 remaining<fuel /\ forall position,viewPosition view=Some position ->
 i<=position /\ position<length b /\ remaining+position+1=fuel+i.
Proof.
 revert i want view remaining;induction fuel as[|fuel IH];intros i want view remaining Run;[discriminate|].
 cbn[viewFuel]in Run;destruct(viewNext b i want)as[output|next want']eqn:Step.
 - inversion Run;subst;split;[lia|].
   intros position Pos;destruct(next_position _ _ _ _ _ Step Pos);subst;lia.
 - destruct(IH _ _ _ _ Run)as[Remaining Position];destruct(next_more _ _ _ _ _ Step)as[Next Inside].
   split;[lia|];intros position Pos;specialize(Position position Pos);subst;lia.
Qed.
Lemma fuel_complete fuel b i want : length b-i<fuel -> exists view remaining,viewFuel fuel b i want=Some(view,remaining).
Proof.
 revert i want;induction fuel as[|fuel IH];intros i want Enough;[lia|].
 cbn[viewFuel];destruct(viewNext b i want)as[view|next want']eqn:Step;[eauto|].
 destruct(next_more _ _ _ _ _ Step)as[Next Inside];apply IH;subst;lia.
Qed.
Definition memberView b i want : MemberView := match viewFuel(S(length b))b i want with
 |Some(view,_)=>view|None=>MemberBad end.
Lemma member_view_run b i want : exists remaining,viewFuel(S(length b))b i want=Some(memberView b i want,remaining).
Proof.
 destruct(fuel_complete(S(length b))b i want ltac:(lia))as[view [remaining Run]].
 unfold memberView;rewrite Run;eauto.
Qed.
End AguaLFrontSourceMemberBudget.
Print Assumptions AguaLFrontSourceMemberBudget.member_view_run.
