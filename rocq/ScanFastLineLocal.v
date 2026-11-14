(** Actual modular Fast line results consume exactly the first source newline.
    The terminal byte read gives bounded positions, so no-progress is impossible
    for successful complete lines, even at a nonzero buffer cursor. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorLineForward
 ScanFastLineNatural ScanFastLineLoop ScanFastEscapeBounds ScanFastLine ScanLineLocal
 ScanCompleteLineLocal ScanLineConsumed.
Import ListNotations ScanTypes ScanCursorResult ScanLineLocal.
Unset Implicit Arguments.
Module ScanFastLineLocal.
Lemma natural_bounds:forall b i value j,ScanFastLineNatural.scanLineFwd b i=Success value j->
 j=0\/(0<j/\j<=length b).
Proof.
 intros b i value j accepted;unfold ScanFastLineNatural.scanLineFwd in accepted.
 destruct(ScanCursor.byteAt b(ScanCursor.skipWs b i)=?10)eqn:newline.
 - apply Nat.eqb_eq in newline.
   assert(inside:ScanCursor.skipWs b i<length b)by(apply ScanFastEscapeBounds.byte_nonzero;rewrite newline;discriminate).
   inversion accepted;right;lia.
 - destruct(length b<=?ScanCursor.skipWs b i);[inversion accepted;auto|].
   destruct(negb(ScanCursor.byteAt b(ScanCursor.skipWs b i)=?123));[discriminate|].
   destruct(ScanFastLineLoop.scanLineLoop b(ScanCursor.skipWs b i+1)true 0 0 LPAbsent)as[result endpoint|tag position];[|discriminate].
   destruct(ScanCursor.byteAt b(ScanCursor.skipWs b endpoint)=?10)eqn:next_newline.
   + apply Nat.eqb_eq in next_newline.
     assert(inside:ScanCursor.skipWs b endpoint<length b)by(apply ScanFastEscapeBounds.byte_nonzero;rewrite next_newline;discriminate).
     inversion accepted;right;lia.
   + destruct(length b<=?ScanCursor.skipWs b endpoint);[inversion accepted;auto|discriminate].
Qed.
Theorem complete:forall width b i value j,length b<width->Forall(fun c=>c<256)b->
 ScanFastLine.scanLineFwd width b i=Success value j->j<>0->
 exists pre,skipn i b=pre++10::skipn j b/\~In 10 pre/\j=i+S(length pre)/\i<j/\j<=length b.
Proof.
 intros width b i value j size bytes accepted nonzero.
 pose proof(ScanFastLine.refines width b i size bytes)as reading;rewrite accepted in reading.
 pose proof(accepted)as natural;rewrite ScanFastLine.natural_refines in natural by assumption.
 destruct(natural_bounds b i value j natural)as[zero|[positive bounded]];[contradiction|].
 destruct j as[|j];[contradiction|];cbn[ScanCursorLineForward.eraseLine]in reading.
 destruct(ScanLineConsumed.complete_prefix(skipn i b)value(skipn(S j)b)(skipn(S j)b)(eq_sym reading))as[pre[E[none _]]].
 exists pre;split;[exact E|];split;[exact none|].
 pose proof(f_equal(@length nat)E)as lengths;rewrite length_app in lengths;cbn[length]in lengths;rewrite !length_skipn in lengths;lia.
Qed.
Theorem incomplete:forall width b i value,length b<width->Forall(fun c=>c<256)b->
 ScanFastLine.scanLineFwd width b i=Success value 0->~In 10(skipn i b).
Proof.
 intros width b i value size bytes accepted;pose proof(ScanFastLine.refines width b i size bytes)as reading;rewrite accepted in reading.
 eapply ScanCompleteLineLocal.incomplete_no_newline;exact(eq_sym reading).
Qed.
Theorem error_position:forall width b i pre tail tag position,
 length b<width->Forall(fun c=>c<256)b->skipn i b=pre++10::tail->~In 10 pre->
 ScanFastLine.scanLineFwd width b i=Failure tag position->
 exists rest,Suffix rest pre/\
 (forall x,Scan.naiveLine(pre++10::x)=err tag(rest++10::x))/\
 position=i+(length pre-length rest)/\i<=position/\position<=i+length pre/\position<length b.
Proof.
 intros width b i pre tail tag position size bytes input none failed.
 pose proof(ScanFastLine.refines width b i size bytes)as reading;rewrite failed,input in reading;cbn[ScanCursorLineForward.eraseLine]in reading.
 destruct(ScanCompleteLineLocal.line pre none)as[[value same]|[source_tag[rest[suffix same]]]];rewrite same in reading;[discriminate|].
 inversion reading;subst source_tag;exists rest;split;[exact suffix|];split;[exact same|].
 pose proof(suffix_length rest pre suffix)as rest_bound.
 pose proof(f_equal(@length nat)input)as input_lengths.
 assert(rest_eq:skipn position b=rest++10::tail)by congruence.
 pose proof(f_equal(@length nat)rest_eq)as rest_lengths.
 rewrite length_skipn,length_app in input_lengths,rest_lengths;cbn[length]in input_lengths,rest_lengths;lia.
Qed.
End ScanFastLineLocal.
Print Assumptions ScanFastLineLocal.complete.
Print Assumptions ScanFastLineLocal.error_position.
