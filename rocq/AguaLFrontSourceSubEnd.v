(** Natural endpoint view of the five actual sub_val reader branches.
    Payload values remain in the real scanner results; this layer records
    only failure zero versus the validated input endpoint. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Compare_dec Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanCursorResult ScanCursorBinderInfo
 ScanCursorNatList ScanCursorNumber ScanFastString AguaLFrontSourceSlotNat.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceSlotNat.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceSubEnd.
Definition readerEnd {A}(r:Result A):nat:=match r with Success _ e=>e|Failure _ _=>0 end.
Definition subEnd b position key value := match key with
 |kBinderInfo=>ScanCursorBinderInfo.scanBinderInfo b value
 |kNondep=>readerEnd(ScanCursorResult.scanBool b value)
 |kUs=>readerEnd(ScanCursorNatList.scanNatList b value)
 |kStr=>readerEnd(ScanFastString.scanString b value)
 |_=>numberSlot b position value end.
Lemma number_slot_bounds b position i:numberSlot b position i<>0 ->
 i<numberSlot b position i /\ numberSlot b position i<=length b.
Proof.
 unfold numberSlot;set(e:=ScanCursorNumber.numEnd b i).
 destruct(e=?i)eqn:Same;[contradiction|].
 destruct(position<?e);[|contradiction].
 intro Nonzero;apply Nat.eqb_neq in Same.
 destruct(num_end_bounds b i)as[Low High];fold e in Low,High.
 destruct(le_dec(length b)i)as[Outside|Inside];[rewrite Nat.max_l in High by exact Outside;lia|].
 rewrite Nat.max_r in High by lia;lia.
Qed.
Lemma natural_list_bounds b i values e:ScanCursorNatList.scanNatList b i=Success values e ->
 i<e /\ e<=length b.
Proof.
 unfold ScanCursorNatList.scanNatList;destruct(ScanCursor.byteAt b i=?91)eqn:Bracket;[|discriminate].
 assert(Inside:i<length b).
 { destruct(lt_dec i(length b));[assumption|].
   unfold ScanCursor.byteAt in Bracket;rewrite nth_overflow in Bracket by lia;discriminate. }
 unfold ScanCursorNatList.scanNatListLoop;intro Run.
 pose proof(ScanCursorNatList.loopFuel_bounds(length b-S i)b(S i)[]true ltac:(lia))as Bounds.
 rewrite Run in Bounds;lia.
Qed.
Theorem sub_end_bounds b position key value:subEnd b position key value<>0 ->
 value<subEnd b position key value /\ subEnd b position key value<=length b.
Proof.
 destruct key;cbn[subEnd];try apply number_slot_bounds.
 - apply ScanCursorBinderInfo.success_bounds.
 - unfold readerEnd;destruct(ScanCursorResult.scanBool b value)as[result endpoint|tag errorPosition]eqn:Run;
   [intro Nonzero;apply(ScanCursorResult.scanBool_bounds b value result endpoint Run)|contradiction].
 - unfold readerEnd;destruct(ScanFastString.scanString b value)as[result endpoint|tag errorPosition]eqn:Run;
   [intro Nonzero;apply(ScanFastString.success_bounds b value result endpoint Run)|contradiction].
 - unfold readerEnd;destruct(ScanCursorNatList.scanNatList b value)as[result endpoint|tag errorPosition]eqn:Run;
   [intro Nonzero;apply(natural_list_bounds b value result endpoint Run)|contradiction].
Qed.
Theorem sub_end_bound b position key value:subEnd b position key value<=length b.
Proof. destruct(Nat.eq_dec(subEnd b position key value)0);[lia|exact(proj2(sub_end_bounds b position key value n))]. Qed.
End AguaLFrontSourceSubEnd.
Print Assumptions AguaLFrontSourceSubEnd.sub_end_bounds.
