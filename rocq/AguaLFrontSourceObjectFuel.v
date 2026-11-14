(** The indexed source object loop is independent of excess fuel.  Its
    progress check is essential: even a supplied slot reader cannot make the
    loop recurse without decreasing the remaining input-length bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorKey ScanCursorValue ScanFastKey
 ScanCursorResult ScanCursorObject.
Import ListNotations ScanTypes ScanCursorResult ScanCursorObject.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceObjectFuel.
Theorem enough {State}(fields:Key->option(Slot State))required first second b i want seen(state:State) :
 length b-i<=first -> length b-i<=second ->
 loopFuel fields required first b i want seen state=loopFuel fields required second b i want seen state.
Proof.
 revert second i want seen state;induction first as[|first IH];intros second i want seen state EnoughFirst EnoughSecond.
 - destruct second as[|second];[reflexivity|].
   cbn[loopFuel];assert(Outside:(i<?length b)=false)by(apply Nat.ltb_ge;lia).
   rewrite Outside;reflexivity.
 - destruct second as[|second].
   + cbn[loopFuel];assert(Outside:(i<?length b)=false)by(apply Nat.ltb_ge;lia).
     rewrite Outside;reflexivity.
   + cbn[loopFuel];destruct(i<?length b)eqn:Inside;[apply Nat.ltb_lt in Inside|reflexivity].
     destruct(Scan.isWs(ScanCursor.byteAt b i));[apply IH;lia|].
     destruct(ScanCursor.byteAt b i=?125);[reflexivity|].
     destruct(ScanCursor.byteAt b i=?44).
     * destruct want;[reflexivity|apply IH;lia].
     * destruct(ScanCursor.byteAt b i=?34);[|reflexivity].
       destruct(negb want);[reflexivity|].
       destruct(ScanCursorKey.keyEnd b(i+1)=?0);[reflexivity|].
       destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i);[reflexivity|].
       destruct(fields(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1))))as[slot|];[|reflexivity].
       destruct(negb(Nat.land seen(mask slot)=?0));[reflexivity|].
       destruct(read slot b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)))state)as[next endpoint|tag position];[|reflexivity].
       destruct(i<?endpoint)eqn:Progress;[apply Nat.ltb_lt in Progress;apply IH;lia|reflexivity].
Qed.
Lemma scan_enough {State}(fields:Key->option(Slot State))required fuel b i want seen(state:State) :
 length b-i<=fuel -> loopFuel fields required fuel b i want seen state=scanLoop fields required b i want seen state.
Proof. intro Enough;unfold scanLoop;apply enough;lia. Qed.
End AguaLFrontSourceObjectFuel.
Print Assumptions AguaLFrontSourceObjectFuel.enough.
