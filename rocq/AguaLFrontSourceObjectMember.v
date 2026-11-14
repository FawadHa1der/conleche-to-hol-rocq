(** Fuel-free source object equation through the verified next_member result.
    It retains actual slot readers and their progress/duplicate/required-field
    checks; later concrete records discharge those reader connections. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursorResult ScanCursorObject
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberLoop AguaLFrontSourceMemberView
 AguaLFrontSourceMemberBudget AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectFuel.
Import ListNotations ScanTypes ScanCursorResult ScanCursorObject AguaLFrontSourceMemberModel
 AguaLFrontSourceMemberLoop AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget
 AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectFuel.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceObjectMember.
Definition finishComplete {State}(fields:Key->option(Slot State))(required:nat)
 (b:Bytes)(seen:nat)(state:State)(view:MemberView) : option(State*nat) := match view with
 |MemberBad=>None
 |MemberClose position want=>
   if want&&negb(seen=?0)then None else
   if negb(Nat.land seen required=?required)then None else Some(state,S position)
 |MemberField position key value=>match fields key with
   |None=>None
   |Some slot=>if negb(Nat.land seen(mask slot)=?0)then None else
    match read slot b value state with
    |Failure _ _=>None
    |Success next endpoint=>if position<?endpoint then
      successOnly(scanLoop fields required b endpoint false(Nat.lor seen(mask slot))next)
      else None end end end.
Lemma finish_complete {State}(fields:Key->option(Slot State))required fuel b seen(state:State)view :
 (forall position,viewPosition view=Some position -> length b-position<=fuel) ->
 finishMember fields required fuel b seen state view=finishComplete fields required b seen state view.
Proof.
 intro Enough;destruct view as[|position want|position key value];try reflexivity.
 cbn[finishMember finishComplete];destruct(fields key)as[slot|];[|reflexivity].
 destruct(negb(Nat.land seen(mask slot)=?0));[reflexivity|].
 destruct(read slot b value state)as[next endpoint|tag errorPosition];[|reflexivity].
 destruct(position<?endpoint)eqn:Progress;[|reflexivity].
 apply Nat.ltb_lt in Progress;rewrite scan_enough;[reflexivity|].
 specialize(Enough position eq_refl);lia.
Qed.
Theorem object_member {State}(fields:Key->option(Slot State))required b i want seen(state:State) :
 successOnly(scanLoop fields required b i want seen state)=
 finishComplete fields required b seen state(memberView b i want).
Proof.
 rewrite <-(@scan_enough State fields required(S(length b))b i want seen state ltac:(lia)).
 rewrite object_prefix;unfold throughMember.
 destruct(member_view_run b i want)as[remaining Run];rewrite Run.
 apply finish_complete;intros position Pos.
 destruct(fuel_budget _ _ _ _ _ _ Run)as[_ Budget].
 specialize(Budget position Pos);lia.
Qed.
Theorem member_words b i want : sourceMemberValue b i(wantCode want)=viewWords(memberView b i want).
Proof.
 unfold sourceMemberValue;rewrite fuel_view_source.
 destruct(member_view_run b i want)as[remaining Run];rewrite Run;reflexivity.
Qed.
End AguaLFrontSourceObjectMember.
Print Assumptions AguaLFrontSourceObjectMember.object_member.
Print Assumptions AguaLFrontSourceObjectMember.member_words.
