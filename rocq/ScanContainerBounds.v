(** Forward bounded positions for the actual indexed list and object loops,
    on successes and failures, including EOF and progress guards. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanCursorValue
 ScanFastKey ScanCursorObject ScanCursorObjectReaders ScanCursorList ScanCursorBounds.
Import ListNotations ScanTypes ScanCursorResult ScanCursorBounds.
Unset Implicit Arguments.
Module ScanContainerBounds.
Definition Fields{State}(fields:Key->option(ScanCursorObject.Slot State)):Prop:=
 forall key slot,fields key=Some slot->forall b i state,i<=length b->Bounds b i(ScanCursorObject.read slot b i state).
Theorem slot:forall State A bit read put,Reader read->forall b i state,i<=length b->
 Bounds b i(ScanCursorObject.read(@ScanCursorObject.slotOf State A bit read put)b i state).
Proof. intros;apply mapped;auto. Qed.
Theorem slot_drop:forall State A bit read,Reader read->forall b i state,i<=length b->
 Bounds b i(ScanCursorObject.read(@ScanCursorObjectReaders.slotDrop State A bit read)b i state).
Proof. intros;apply slot;assumption. Qed.
Theorem object_loop:forall State fields required,@Fields State fields->forall fuel b i want seen state,
 i<=length b->Bounds b i(ScanCursorObject.loopFuel fields required fuel b i want seen state).
Proof.
 intros State fields required FieldBounds fuel;induction fuel as[|fuel IH];intros b i want seen state Inside.
 - split;cbn[ScanCursorObject.loopFuel cursor];lia.
 - cbn[ScanCursorObject.loopFuel];destruct(i<?length b)eqn:InRange;[apply Nat.ltb_lt in InRange|split;cbn[cursor];lia].
   destruct(Scan.isWs(ScanCursor.byteAt b i)).
   + eapply weaken with(j:=S i);[lia|apply IH;lia].
   + destruct(ScanCursor.byteAt b i=?125).
     * destruct(want&&negb(seen=?0));[split;cbn[cursor];lia|].
       destruct(negb(Nat.land seen required=?required));split;cbn[cursor];lia.
     * destruct(ScanCursor.byteAt b i=?44).
       -- destruct want;[split;cbn[cursor];lia|eapply weaken with(j:=S i);[lia|apply IH;lia]].
       -- destruct(ScanCursor.byteAt b i=?34);[|split;cbn[cursor];lia].
          destruct(negb want);[split;cbn[cursor];lia|].
          destruct(ScanCursorKey.keyEnd b(i+1)=?0)eqn:Key;[split;cbn[cursor];lia|].
          apply Nat.eqb_neq in Key;destruct(ScanCursorKey.keyEnd_bounds b(i+1)Key)as[KeyLow KeyHigh].
          destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i)eqn:Value;[split;cbn[cursor];lia|].
          apply Nat.eqb_neq in Value;destruct(ScanCursorValue.bounds b i(ScanCursorKey.keyEnd b(i+1))ltac:(lia)KeyHigh Value)as[ValueLow ValueHigh].
          destruct(fields(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1))))as[field|]eqn:Selected;[|split;cbn[cursor];lia].
          destruct(negb(Nat.land seen(ScanCursorObject.mask field)=?0));[split;cbn[cursor];lia|].
          pose proof(FieldBounds _ field Selected b _ state ValueHigh)as ReadBounds.
          destruct(ScanCursorObject.read field b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)))state)as[next endpoint|tag position].
          ++ unfold Bounds in ReadBounds;cbn[cursor]in ReadBounds;destruct(i<?endpoint);[eapply weaken with(j:=endpoint);[lia|apply IH;lia]|split;cbn[cursor];lia].
          ++ unfold Bounds in *;cbn[cursor]in *;lia.
Qed.
Theorem object:forall State fields required initial,@Fields State fields->
 Reader(ScanCursorObject.scanObject fields required initial).
Proof.
 intros State fields required initial FieldBounds b i Inside;unfold ScanCursorObject.scanObject.
 destruct(ScanCursor.byteAt b i=?123)eqn:Open;[|split;cbn[cursor];lia].
 apply Nat.eqb_eq in Open;pose proof(ScanCursorValue.byte_inside b i 123 ltac:(lia)Open)as Start.
 eapply weaken with(j:=S i);[lia|apply object_loop;[exact FieldBounds|lia]].
Qed.
Theorem list_loop:forall A start read,@Reader A read->forall fuel b i acc want,
 i<=length b->Bounds b i(ScanCursorList.loopFuel start read fuel b i acc want).
Proof.
 intros A start read ReadBounds fuel;induction fuel as[|fuel IH];intros b i acc want Inside.
 - split;cbn[ScanCursorList.loopFuel cursor];lia.
 - cbn[ScanCursorList.loopFuel];destruct(i<?length b)eqn:InRange;[apply Nat.ltb_lt in InRange|split;cbn[cursor];lia].
   destruct(Scan.isWs(ScanCursor.byteAt b i));[eapply weaken with(j:=S i);[lia|apply IH;lia]|].
   destruct(ScanCursor.byteAt b i=?93);[destruct(want&&negb(length acc=?0));split;cbn[cursor];lia|].
   destruct(ScanCursor.byteAt b i=?44);[destruct want;[split;cbn[cursor];lia|eapply weaken with(j:=S i);[lia|apply IH;lia]]|].
   destruct(start(ScanCursor.byteAt b i));[|split;cbn[cursor];lia].
   destruct(negb want);[split;cbn[cursor];lia|].
   pose proof(ReadBounds b i Inside)as Read.
   destruct(read b i)as[value endpoint|tag position];[|exact Read].
   unfold Bounds in Read;cbn[cursor]in Read;destruct(i<?endpoint);[eapply weaken with(j:=endpoint);[lia|apply IH;lia]|split;cbn[cursor];lia].
Qed.
Theorem list_reader:forall A start read,@Reader A read->Reader(ScanCursorList.scanList start read).
Proof.
 intros A start read ReadBounds b i Inside;unfold ScanCursorList.scanList.
 destruct(ScanCursor.byteAt b i=?91)eqn:Open;[|split;cbn[cursor];lia].
 apply Nat.eqb_eq in Open;pose proof(ScanCursorValue.byte_inside b i 91 ltac:(lia)Open)as Start.
 eapply weaken with(j:=S i);[lia|apply list_loop;[exact ReadBounds|lia]].
Qed.
End ScanContainerBounds.
Print Assumptions ScanContainerBounds.object.
Print Assumptions ScanContainerBounds.list_reader.
