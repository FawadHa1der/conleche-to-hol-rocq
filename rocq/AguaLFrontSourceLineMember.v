(** Complete direct source line equation through the verified next_member
    view. It preserves the actual index/payload parser and all progress checks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursorResult ScanCursorNumber ScanCursorWord ScanCursorLineControl
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceObjectPrefix
 AguaLFrontSourceLineClose AguaLFrontSourceLinePrefix AguaLFrontSourceLineFuel.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget
 AguaLFrontSourceObjectPrefix AguaLFrontSourceLineClose AguaLFrontSourceLinePrefix AguaLFrontSourceLineFuel.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineMember.
Definition finishLineComplete(readers:Key->option(Bytes->nat->Result LinePayload))
 b kind index pl view:option(LineRec*nat):=match view with
 |MemberBad=>None
 |MemberClose position want=>successOnly(lineCloseSource position want kind index pl)
 |MemberField position key value=>match Scan.indexKey key with
 |Some ik=>if negb(kind=?0)then None else
 let endpoint:=ScanCursorNumber.numEnd b value in
 if endpoint=?value then None else
 if position<?endpoint then successOnly(ScanCursorLineControl.scanLoop readers b endpoint false
 (ScanCursorLineControl.kind ik)(ScanCursorWord.readNatAt b value endpoint)pl)else None
 |None=>match readers key with
 |None=>None
 |Some parse=>if negb(isAbsent pl)then None else
 match parse b value with
 |Failure _ _=>None
 |Success payload endpoint=>if position<?endpoint then
 successOnly(ScanCursorLineControl.scanLoop readers b endpoint false kind index payload)else None end end end end.
Lemma line_finish_complete readers fuel b kind index pl view:
 (forall position,viewPosition view=Some position->length b-position<=fuel)->
 finishLineMember readers fuel b kind index pl view=finishLineComplete readers b kind index pl view.
Proof.
 intro Enough;destruct view as[|position want|position key value];try reflexivity.
 cbn[finishLineMember finishLineComplete];destruct(Scan.indexKey key)as[ik|].
 - destruct(negb(kind=?0));[reflexivity|].
   destruct(ScanCursorNumber.numEnd b value=?value);[reflexivity|].
   destruct(position<?ScanCursorNumber.numEnd b value)eqn:Progress;[|reflexivity].
   apply Nat.ltb_lt in Progress;rewrite line_scan_enough;[reflexivity|specialize(Enough position eq_refl);lia].
 - destruct(readers key)as[parse|];[|reflexivity].
   destruct(negb(isAbsent pl));[reflexivity|].
   destruct(parse b value)as[payload endpoint|tag error];[|reflexivity].
   destruct(position<?endpoint)eqn:Progress;[|reflexivity].
   apply Nat.ltb_lt in Progress;rewrite line_scan_enough;[reflexivity|specialize(Enough position eq_refl);lia].
Qed.
Theorem line_member readers b i want kind index pl:
 successOnly(ScanCursorLineControl.scanLoop readers b i want kind index pl)=
 finishLineComplete readers b kind index pl(memberView b i want).
Proof.
 rewrite <-(line_scan_enough readers(S(length b))b i want kind index pl ltac:(lia)).
 rewrite line_prefix;unfold throughLineMember.
 destruct(member_view_run b i want)as[remaining Run];rewrite Run.
 apply line_finish_complete;intros position Pos.
 destruct(fuel_budget _ _ _ _ _ _ Run)as[_ Budget];specialize(Budget position Pos);lia.
Qed.
End AguaLFrontSourceLineMember.
Print Assumptions AguaLFrontSourceLineMember.line_member.
