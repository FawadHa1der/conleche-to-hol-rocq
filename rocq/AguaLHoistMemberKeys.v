(** Physical member-key layout for the actual type-then-rules traversal.
    Only the concrete tag selects whether a stored RHS vector is present. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLHoistFrame AguaLHoistBlockCode AguaLHoistRuleKeys.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistFrame AguaLHoistBlockCode AguaLHoistRuleKeys.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistMemberKeys.
Definition MemberKeys m pointer keys:=exists tail,keys=memberType m pointer::tail/\
 if X64Words.eqb(readWord m(tier0 68)pointer)(W 5)then
 U(readWord m(tier0 68)(add pointer(W 8)))=Z.of_nat(List.length tail)/\
 RuleKeys m(readWord m(tier0 68)(add pointer(W 7)))(W 0)tail
 else tail=[].
Theorem read m final address:HoistFrame m final->readWord final(tier0 68)address=readWord m(tier0 68)address.
Proof. intro Frame;unfold readWord;rewrite(hoist_frame_arrays _ _ Frame(tier0 68))by(cbv[arr tier0];lia||discriminate);reflexivity. Qed.
Theorem frame m final pointer keys:HoistFrame m final->MemberKeys m pointer keys->MemberKeys final pointer keys.
Proof.
 intros Frame[tail[Head Rest]];exists tail;split.
 - unfold memberType;rewrite(read m final _ Frame);exact Head.
 - rewrite(read m final _ Frame);destruct(X64Words.eqb(readWord m(tier0 68)pointer)(W 5));[|exact Rest].
   destruct Rest as[Count Keys];split.
   + rewrite(read m final _ Frame);exact Count.
   + rewrite(read m final _ Frame);apply(AguaLHoistRuleKeys.frame m final _ tail Frame);exact Keys.
Qed.
End AguaLHoistMemberKeys.
Print Assumptions AguaLHoistMemberKeys.frame.
