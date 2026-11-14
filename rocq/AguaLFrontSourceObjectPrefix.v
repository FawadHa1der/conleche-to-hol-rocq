(** Exact factorization of the source object loop through the next_member
    prefix.  Error tags are deliberately erased here because the L scanner
    represents all object failures by the same zero endpoint. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorKey ScanCursorValue ScanFastKey
 ScanCursorResult ScanCursorObject AguaLFrontSourceMemberView.
Import ListNotations ScanTypes ScanCursorResult ScanCursorObject AguaLFrontSourceMemberView.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceObjectPrefix.
Definition successOnly {A}(result:Result A) : option(A*nat) := match result with
 |Success value endpoint=>Some(value,endpoint)
 |Failure _ _=>None end.
Definition finishMember {State}(fields:Key->option(Slot State))(required fuel:nat)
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
      successOnly(loopFuel fields required fuel b endpoint false(Nat.lor seen(mask slot))next)
      else None end end end.
Definition throughMember {State}(fields:Key->option(Slot State))(required fuel:nat)
 (b:Bytes)(i:nat)(want:bool)(seen:nat)(state:State) :=
 match viewFuel fuel b i want with
 |None=>None
 |Some(view,remaining)=>finishMember fields required remaining b seen state view end.
Lemma quote_finish {State}(fields:Key->option(Slot State))required fuel b i want seen(state:State) :
 finishMember fields required fuel b seen state(quoteView b i want)=
 successOnly(
 if negb want then Failure expectedComma i else
 let ending:=ScanCursorKey.keyEnd b(i+1)in
 let value:=ScanCursorValue.valueAt b i ending in
 if ending=?0 then Failure expectedKey i else
 if value=?i then Failure expectedColon i else
 match fields(ScanFastKey.keyAt b i(ending-(i+1)))with
 |None=>Failure unknownKey i
 |Some slot=>if negb(Nat.land seen(mask slot)=?0)then Failure duplicateKey i else
   match read slot b value state with
   |Failure tag position=>Failure tag position
   |Success next endpoint=>if i<?endpoint then
     loopFuel fields required fuel b endpoint false(Nat.lor seen(mask slot))next
     else Failure noProgress i end end).
Proof.
 unfold quoteView;destruct(negb want);[reflexivity|].
 destruct(ScanCursorKey.keyEnd b(i+1)=?0);[reflexivity|].
 destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i);[reflexivity|].
 cbn[finishMember];destruct(fields(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1))));[|reflexivity].
 destruct(negb(Nat.land seen(mask s)=?0));[reflexivity|].
 destruct(read s b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)))state)as[next endpoint|tag position];[|reflexivity].
 destruct(i<?endpoint);reflexivity.
Qed.
Theorem object_prefix {State}(fields:Key->option(Slot State))required fuel b i want seen(state:State) :
 successOnly(loopFuel fields required fuel b i want seen state)=
 throughMember fields required fuel b i want seen state.
Proof.
 revert i want;induction fuel as[|fuel IH];intros i want;[reflexivity|].
 unfold throughMember;cbn[viewFuel];unfold viewNext;cbn[loopFuel].
 destruct(i<?length b);[|reflexivity].
 destruct(Scan.isWs(ScanCursor.byteAt b i));[apply IH|].
 destruct(ScanCursor.byteAt b i=?125).
 - cbn[finishMember];destruct(want&&negb(seen=?0)),(negb(Nat.land seen required=?required));reflexivity.
 - destruct(ScanCursor.byteAt b i=?44).
   + destruct want;[reflexivity|apply IH].
   + destruct(ScanCursor.byteAt b i=?34);[symmetry;apply quote_finish|reflexivity].
Qed.
End AguaLFrontSourceObjectPrefix.
Print Assumptions AguaLFrontSourceObjectPrefix.object_prefix.
