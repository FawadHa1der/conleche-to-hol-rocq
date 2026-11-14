(** Cursor bounds for the original numeric-name and variant-valued hints
    loops, whose source control predates the common object factoring. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorLiteral
 ScanCursorKey ScanCursorValue ScanCursorNumber ScanCursorWord ScanFastKey ScanCursorBinderInfo
 ScanCursorNumName ScanCursorHints ScanCursorBounds.
Import ListNotations ScanTypes ScanCursorResult ScanCursorBounds.
Unset Implicit Arguments.
Module ScanSpecialBounds.
Lemma num_name_loop:forall fuel b i want seen n pre,i<=List.length b->
 Bounds b i(ScanCursorNumName.loopFuel fuel b i want seen n pre).
Proof.
 induction fuel as[|fuel IH];intros b i want seen n pre Inside.
 - split;cbn[ScanCursorNumName.loopFuel cursor];lia.
 - cbn[ScanCursorNumName.loopFuel];destruct(i<?List.length b)eqn:InRange;[apply Nat.ltb_lt in InRange|split;cbn[cursor];lia].
   destruct(Scan.isWs(ScanCursor.byteAt b i));[eapply weaken with(j:=S i);[lia|apply IH;lia]|].
   destruct(ScanCursor.byteAt b i=?125).
   + destruct(want&&negb(seen=?0));[split;cbn[cursor];lia|].
     destruct(negb(Nat.land seen 3=?3));split;cbn[cursor];lia.
   + destruct(ScanCursor.byteAt b i=?44);[destruct want;[split;cbn[cursor];lia|eapply weaken with(j:=S i);[lia|apply IH;lia]]|].
     destruct(ScanCursor.byteAt b i=?34);[|split;cbn[cursor];lia].
     destruct(negb want);[split;cbn[cursor];lia|].
     destruct(ScanCursorKey.keyEnd b(i+1)=?0)eqn:Key;[split;cbn[cursor];lia|].
     apply Nat.eqb_neq in Key;destruct(ScanCursorKey.keyEnd_bounds b(i+1)Key)as[KeyLow KeyHigh].
     destruct(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))=?i)eqn:Value;[split;cbn[cursor];lia|].
     apply Nat.eqb_neq in Value;destruct(ScanCursorValue.bounds b i(ScanCursorKey.keyEnd b(i+1))ltac:(lia)KeyHigh Value)as[ValueLow ValueHigh].
     pose proof(number_end b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1)))ValueHigh)as[NumberLow NumberHigh].
     destruct(ScanFastKey.keyAt b i(ScanCursorKey.keyEnd b(i+1)-(i+1)));try solve[split;cbn[cursor];lia].
     all:repeat match goal with|-context[if ?test then _ else _]=>destruct test end.
     all:try solve[split;cbn[cursor];lia].
     all:eapply weaken with(j:=ScanCursorNumber.numEnd b(ScanCursorValue.valueAt b i(ScanCursorKey.keyEnd b(i+1))));[lia|apply IH;lia].
Qed.
Theorem num_name:Reader ScanCursorNumName.scanNumName.
Proof.
 intros b i Inside;unfold ScanCursorNumName.scanNumName.
 destruct(ScanCursor.byteAt b i=?123)eqn:Open;[|split;cbn[cursor];lia].
 apply Nat.eqb_eq in Open;pose proof(ScanCursorValue.byte_inside b i 123 ltac:(lia)Open)as Start.
 eapply weaken with(j:=S i);[lia|apply num_name_loop;lia].
Qed.
Lemma regular:forall b p,p<=List.length b->Bounds b p(ScanCursorHints.regular b p).
Proof.
 intros b p Inside;unfold ScanCursorHints.regular.
 destruct(ScanCursorKey.keyEnd b(p+1)=?0)eqn:Key;[split;cbn[cursor];lia|].
 apply Nat.eqb_neq in Key;destruct(ScanCursorKey.keyEnd_bounds b(p+1)Key)as[KeyLow KeyHigh].
 destruct(ScanFastKey.keyAt b p(ScanCursorKey.keyEnd b(p+1)-(p+1)));try solve[split;cbn[cursor];lia].
 destruct(ScanCursorValue.valueAt b p(ScanCursorKey.keyEnd b(p+1))=?p)eqn:Value;[split;cbn[cursor];lia|].
 apply Nat.eqb_neq in Value;destruct(ScanCursorValue.bounds b p(ScanCursorKey.keyEnd b(p+1))ltac:(lia)KeyHigh Value)as[ValueLow ValueHigh].
 pose proof(number_end b(ScanCursorValue.valueAt b p(ScanCursorKey.keyEnd b(p+1)))ValueHigh)as[NumberLow NumberHigh].
 destruct(ScanCursorNumber.numEnd b(ScanCursorValue.valueAt b p(ScanCursorKey.keyEnd b(p+1)))=?ScanCursorValue.valueAt b p(ScanCursorKey.keyEnd b(p+1)));[split;cbn[cursor];lia|].
 pose proof(skip Scan.isWs b _ NumberHigh)as[SkipLow SkipHigh].
 destruct(ScanCursor.byteAt b(ScanCursor.skipWs b(ScanCursorNumber.numEnd b(ScanCursorValue.valueAt b p(ScanCursorKey.keyEnd b(p+1)))))=?125)eqn:Close.
 - apply Nat.eqb_eq in Close;pose proof(ScanCursorValue.byte_inside b _ 125 ltac:(lia)Close)as Last.
   unfold ScanCursor.skipWs in *;split;cbn[cursor];lia.
 - unfold ScanCursor.skipWs in *;split;cbn[cursor];lia.
Qed.
Theorem hints:Reader ScanCursorHints.scanHints.
Proof.
 intros b i Inside;unfold ScanCursorHints.scanHints.
 destruct(ScanCursor.byteAt b i=?34).
 - destruct(ScanCursorLiteral.matchLit b(i+1)(bytes "abbrev""")0)eqn:Abbrev.
   + pose proof(ScanCursorBinderInfo.matching_bound b(i+1)(bytes "abbrev""")ltac:(vm_compute;lia)Abbrev)as Bound.
     cbn[bytes List.length]in Bound;split;cbn[cursor];lia.
   + destruct(ScanCursorLiteral.matchLit b(i+1)(bytes "opaque""")0)eqn:Opaque;[|split;cbn[cursor];lia].
     pose proof(ScanCursorBinderInfo.matching_bound b(i+1)(bytes "opaque""")ltac:(vm_compute;lia)Opaque)as Bound.
     cbn[bytes List.length]in Bound;split;cbn[cursor];lia.
 - destruct(ScanCursor.byteAt b i=?123)eqn:Open;[|split;cbn[cursor];lia].
   apply Nat.eqb_eq in Open;pose proof(ScanCursorValue.byte_inside b i 123 ltac:(lia)Open)as Start.
   pose proof(skip Scan.isWs b(i+1)ltac:(lia))as[SkipLow SkipHigh].
   destruct(negb(ScanCursor.byteAt b(ScanCursor.skipWs b(i+1))=?34));[split;cbn[cursor];lia|].
   change(Bounds b i(ScanCursorHints.regular b(ScanCursor.skipWs b(i+1)))).
   eapply weaken with(j:=ScanCursor.skipWs b(i+1));[unfold ScanCursor.skipWs;lia|apply regular;exact SkipHigh].
Qed.
End ScanSpecialBounds.
Print Assumptions ScanSpecialBounds.num_name.
Print Assumptions ScanSpecialBounds.hints.
