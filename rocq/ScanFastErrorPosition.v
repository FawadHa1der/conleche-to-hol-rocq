(** Exact error cursor bounds for the complete Fast reader, including EOF.
    This supplies the information that erasing a cursor to a suffix loses. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorKey ScanCursorValue
 ScanCursorNumber ScanCursorNatList ScanFastKey ScanCursorObject ScanCursorPayload ScanCursorLineControl
 ScanFastLineLoop ScanFastLineNatural ScanFastLine ScanCursorBounds ScanContainerBounds
 ScanSpecialBounds ScanObjectBounds.
Import ListNotations ScanTypes ScanCursorResult ScanCursorBounds.
Unset Implicit Arguments.
Module ScanFastErrorPosition.
Lemma level_pair:forall imax,Reader(ScanCursorPayload.levelPair imax).
Proof.
 intros imax b i Inside;unfold ScanCursorPayload.levelPair;pose proof(nat_list b i Inside)as Bound.
 destruct(ScanCursorNatList.scanNatList b i)as[values endpoint|tag position];[|exact Bound].
 destruct values as[|a[|d[|extra rest]]];try exact Bound;split;cbn[cursor];lia.
Qed.
Theorem payload:forall key read,ScanCursorPayload.readers key=Some read->Reader read.
Proof.
 intros key read Selected;destruct key;cbn[ScanCursorPayload.readers]in Selected;try discriminate;inversion Selected;subst read.
 all:first[apply level_pair|apply header|intros b i Inside;apply mapped;
 first[apply natural|apply string|apply quoted_nat|apply ScanSpecialBounds.num_name|
 apply ScanObjectBounds.strname|apply ScanObjectBounds.appexpr|apply ScanObjectBounds.lamexpr|
 apply ScanObjectBounds.forallexpr|apply ScanObjectBounds.letexpr|apply ScanObjectBounds.constexpr|
 apply ScanObjectBounds.projexpr|apply ScanObjectBounds.axiomdecl|apply ScanObjectBounds.defdecl|
 apply ScanObjectBounds.thmdecl|apply ScanObjectBounds.opaquedecl|apply ScanObjectBounds.quotdecl|
 apply ScanObjectBounds.inddecl];exact Inside].
Qed.
Lemma loop:forall fuel b i want kind index pl,i<=length b->
 Bounds b i(ScanCursorLineControl.loopFuel ScanCursorPayload.readers fuel b i want kind index pl).
Proof.
 induction fuel as[|fuel IH];intros b i want kind index pl Inside.
 - split;cbn[ScanCursorLineControl.loopFuel cursor];lia.
 - cbn[ScanCursorLineControl.loopFuel];destruct(i<?length b)eqn:InRange;[apply Nat.ltb_lt in InRange|split;cbn[cursor];lia].
   destruct(Scan.isWs(ScanCursor.byteAt b i));[eapply weaken with(j:=S i);[lia|apply IH;lia]|].
   destruct(ScanCursor.byteAt b i=?125).
   + destruct(want&&(negb(kind=?0)||negb(isAbsent pl)));[split;cbn[cursor];lia|].
     destruct pl;destruct kind as[|[|[|[|kind]]]];split;cbn[cursor];lia.
   + destruct(ScanCursor.byteAt b i=?44);[destruct want;[split;cbn[cursor];lia|eapply weaken with(j:=S i);[lia|apply IH;lia]]|].
     destruct(ScanCursor.byteAt b i=?34);[|split;cbn[cursor];lia].
     destruct(negb want);[split;cbn[cursor];lia|].
     destruct(ScanCursorKey.keyEnd b(i+1)=?0)eqn:Key;[split;cbn[cursor];lia|].
     apply Nat.eqb_neq in Key;destruct(ScanCursorKey.keyEnd_bounds b(i+1)Key)as[KeyLow KeyHigh].
     destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i)eqn:Value;[split;cbn[cursor];lia|].
     apply Nat.eqb_neq in Value;destruct(ScanCursorValue.bounds b i(ScanCursorKey.keyEnd b(i+1))ltac:(lia)KeyHigh Value)as[ValueLow ValueHigh].
     destruct(Scan.indexKey(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1))))as[key|].
     * destruct(negb(kind=?0));[split;cbn[cursor];lia|].
       pose proof(number_end b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)))ValueHigh)as[NumberLow NumberHigh].
       destruct(ScanCursorNumber.numEnd b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)))=?ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)));[split;cbn[cursor];lia|].
       destruct(i<?ScanCursorNumber.numEnd b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))));[|split;cbn[cursor];lia].
       eapply weaken with(j:=ScanCursorNumber.numEnd b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))));[lia|apply IH;lia].
     * destruct(ScanCursorPayload.readers(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1))))as[read|]eqn:Selected;[|split;cbn[cursor];lia].
       destruct(negb(isAbsent pl));[split;cbn[cursor];lia|].
       pose proof(payload _ read Selected b _ ValueHigh)as Bound.
       destruct(read b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))))as[value endpoint|tag position];unfold Bounds in Bound;cbn[cursor]in Bound.
       -- destruct(i<?endpoint);[eapply weaken with(j:=endpoint);[lia|apply IH;lia]|split;cbn[cursor];lia].
       -- unfold Bounds;cbn[cursor];lia.
Qed.
Theorem line_loop:forall b i want kind index pl,i<=length b->
 Bounds b i(ScanFastLineLoop.scanLineLoop b i want kind index pl).
Proof. intros;unfold ScanFastLineLoop.scanLineLoop;rewrite ScanFastLineLoop.loop_spec;apply loop;assumption. Qed.
Theorem natural_error:forall b i tag position,i<=length b->
 ScanFastLineNatural.scanLineFwd b i=Failure tag position->i<=position/\position<=length b.
Proof.
 intros b i tag position Inside Run;unfold ScanFastLineNatural.scanLineFwd in Run.
 pose proof(skip Scan.isWs b i Inside)as[StartLow StartHigh].
 destruct(ScanCursor.byteAt b(ScanCursor.skipWs b i)=?10);[discriminate|].
 destruct(length b<=?ScanCursor.skipWs b i)eqn:End;[discriminate|];apply Nat.leb_gt in End.
 destruct(negb(ScanCursor.byteAt b(ScanCursor.skipWs b i)=?123));[inversion Run;unfold ScanCursor.skipWs in *;lia|].
 pose proof(line_loop b(ScanCursor.skipWs b i+1)true 0 0 LPAbsent ltac:(lia))as Bound.
 destruct(ScanFastLineLoop.scanLineLoop b(ScanCursor.skipWs b i+1)true 0 0 LPAbsent)as[value endpoint|sourceTag p];unfold Bounds in Bound;cbn[cursor]in Bound.
 - pose proof(skip Scan.isWs b endpoint ltac:(lia))as[LastLow LastHigh].
   destruct(ScanCursor.byteAt b(ScanCursor.skipWs b endpoint)=?10);[discriminate|].
   destruct(length b<=?ScanCursor.skipWs b endpoint);[discriminate|].
   inversion Run;unfold ScanCursor.skipWs in *;lia.
 - inversion Run;unfold ScanCursor.skipWs in *;lia.
Qed.
Theorem error:forall width b i tag position,length b<width->Forall(fun c=>c<256)b->i<=length b->
 ScanFastLine.scanLineFwd width b i=Failure tag position->i<=position/\position<=length b.
Proof. intros width b i tag position Size Bytes Inside Run;rewrite ScanFastLine.natural_refines in Run by assumption;eapply natural_error;eassumption. Qed.
Theorem relative:forall width b i tag position,length b<width->Forall(fun c=>c<256)b->i<=length b->
 ScanFastLine.scanLineFwd width b i=Failure tag position->
 position-i=length(skipn i b)-length(skipn position b).
Proof. intros;pose proof(error width b i tag position H H0 H1 H2);rewrite !length_skipn;lia. Qed.
End ScanFastErrorPosition.
Print Assumptions ScanFastErrorPosition.error.
Print Assumptions ScanFastErrorPosition.relative.
