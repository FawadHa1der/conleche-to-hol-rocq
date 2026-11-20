(** Source object/list success stays within the physical input, regardless
    of child payloads. Their explicit progress checks also give strict cursor
    advancement; these facts justify exact word endpoints in nested calls. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorObject ScanCursorList.
Import ListNotations ScanTypes ScanCursorResult.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceContainerBounds.
Theorem object_loop_bounds State(fields:Key->option(ScanCursorObject.Slot State))required fuel b i want seen state next endpoint:
 ScanCursorObject.loopFuel fields required fuel b i want seen state=Success next endpoint->i<endpoint<=length b.
Proof.
 revert i want seen state;induction fuel as[|fuel IH];intros i want seen state Run;[discriminate|].
 cbn[ScanCursorObject.loopFuel]in Run;destruct(i<?length b)eqn:Inside;[apply Nat.ltb_lt in Inside|discriminate].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[specialize(IH _ _ _ _ Run);lia|].
 destruct(ScanCursor.byteAt b i=?125).
 - destruct(want&&negb(seen=?0)),(negb(Nat.land seen required=?required));inversion Run;lia.
 - destruct(ScanCursor.byteAt b i=?44);[destruct want;[discriminate|specialize(IH _ _ _ _ Run);lia]|].
   destruct(ScanCursor.byteAt b i=?34);[|discriminate];destruct want;cbn[negb]in Run;[|discriminate].
   repeat match type of Run with
   |context[if ?test then _ else _]=>destruct test eqn:?;try discriminate
   |context[fields ?key]=>destruct(fields key)as[slot|];try discriminate
   |context[ScanCursorObject.read ?slot ?b ?start ?state]=>destruct(ScanCursorObject.read slot b start state)as[value ending|tag error];try discriminate
   end.
   specialize(IH _ _ _ _ Run);match goal with H:Nat.ltb _ _=true|-_=>apply Nat.ltb_lt in H end;lia.
Qed.
Theorem object_success_bounds State(fields:Key->option(ScanCursorObject.Slot State))required initial b i next endpoint:
 ScanCursorObject.scanObject fields required initial b i=Success next endpoint->i<endpoint<=length b.
Proof.
 unfold ScanCursorObject.scanObject,ScanCursorObject.scanLoop;destruct(ScanCursor.byteAt b i=?123);[|discriminate].
 intro Run;pose proof(object_loop_bounds State fields required(length b-S i)b(S i)true 0 initial next endpoint Run);lia.
Qed.
Theorem list_loop_bounds A start(reader:Bytes->nat->Result A)fuel b i acc want values endpoint:
 ScanCursorList.loopFuel start reader fuel b i acc want=Success values endpoint->i<endpoint<=length b.
Proof.
 revert i acc want;induction fuel as[|fuel IH];intros i acc want Run;[discriminate|].
 cbn[ScanCursorList.loopFuel]in Run;destruct(i<?length b)eqn:Inside;[apply Nat.ltb_lt in Inside|discriminate].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[specialize(IH _ _ _ Run);lia|].
 destruct(ScanCursor.byteAt b i=?93).
 - destruct(want&&negb(length acc=?0));inversion Run;lia.
 - destruct(ScanCursor.byteAt b i=?44);[destruct want;[discriminate|specialize(IH _ _ _ Run);lia]|].
   destruct(start(ScanCursor.byteAt b i));[|discriminate];destruct want;cbn[negb]in Run;[|discriminate].
   destruct(reader b i)as[value ending|tag error];[|discriminate].
   destruct(i<?ending)eqn:Progress;[|discriminate];apply Nat.ltb_lt in Progress;specialize(IH _ _ _ Run);lia.
Qed.
Theorem list_success_bounds A start(reader:Bytes->nat->Result A)b i values endpoint:
 ScanCursorList.scanList start reader b i=Success values endpoint->i<endpoint<=length b.
Proof.
 unfold ScanCursorList.scanList,ScanCursorList.scanListLoop;destruct(ScanCursor.byteAt b i=?91);[|discriminate].
 intro Run;pose proof(list_loop_bounds A start reader(length b-S i)b(S i)[]true values endpoint Run);lia.
Qed.
End AguaLFrontSourceContainerBounds.
Print Assumptions AguaLFrontSourceContainerBounds.object_success_bounds.
Print Assumptions AguaLFrontSourceContainerBounds.list_success_bounds.
