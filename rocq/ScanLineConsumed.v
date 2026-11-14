(** Exact consumed-prefix facts for source successful lines. The loop suffix
    fact follows from its checked indexed execution, with no callback oracle. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanLineLocal ScanCompleteLineLocal
 ScanCursorResult ScanCursorLineControl ScanFastLineLoop ScanCursorLineForward.
Import ListNotations ScanTypes ScanLineLocal.
Unset Implicit Arguments.
Module ScanLineConsumed.
Lemma suffix_skip:forall n b,Suffix(skipn n b)b.
Proof. intros n b;exists(firstn n b);symmetry;apply firstn_skipn. Qed.
Theorem loop_suffix:forall input,
 Suffix(resultRest(Scan.run Scan.lineStep input(Scan.mkLineState true None LPAbsent)))input.
Proof.
 intro input;pose proof(ScanFastLineLoop.refines input 0 true 0 0 LPAbsent ltac:(lia))as reading.
 cbn[skipn ScanCursorLineControl.index]in reading;rewrite <-reading.
 destruct(ScanFastLineLoop.scanLineLoop input 0 true 0 0 LPAbsent);apply suffix_skip.
Qed.
Theorem no_newline_not_complete:forall input value rest leftover,~In 10 input->
 Scan.naiveLine input<>ok(value,Some rest)leftover.
Proof.
 intros input value rest leftover none accepted;rewrite ScanCursorLineForward.naiveLine_head in accepted.
 pose proof(suffix_drop Scan.isWs input)as outside.
 destruct(Scan.dropWhile Scan.isWs input)as[|c inside]eqn:dropped;[discriminate|].
 pose proof(suffix_no_newline(c::inside)input outside none)as inner_none.
 rewrite ScanCursorLineForward.head_cons in accepted.
 rewrite(ScanCompleteLineLocal.head_not_newline c inside inner_none)in accepted.
 destruct(c=?123);[|discriminate].
 unfold ScanCursorLineForward.bodyList in accepted.
 pose proof(loop_suffix inside)as result_suffix.
 destruct(Scan.run Scan.lineStep inside(Scan.mkLineState true None LPAbsent))as[record tail|tag tail]eqn:run;[|discriminate].
 change(Suffix tail inside)in result_suffix.
 pose proof(suffix_no_newline tail inside result_suffix(no_newline_tail c inside inner_none))as tail_none.
 unfold ScanCursorLineForward.finishList in accepted.
 pose proof(suffix_drop Scan.isWs tail)as finish_suffix.
 destruct(Scan.dropWhile Scan.isWs tail)as[|d suffix]eqn:finish;[discriminate|].
 rewrite ScanCursorLineForward.tail_cons in accepted.
 rewrite(ScanCompleteLineLocal.head_not_newline d suffix(suffix_no_newline(d::suffix)tail finish_suffix tail_none))in accepted;discriminate.
Qed.
Theorem complete_prefix:forall input value rest leftover,
 Scan.naiveLine input=ok(value,Some rest)leftover->
 exists pre,input=pre++10::rest/\~In 10 pre/\leftover=rest.
Proof.
 intros input value rest leftover accepted;destruct(in_dec Nat.eq_dec 10 input)as[found|none].
 - destruct(split_first input found)as[pre[tail[E no_newline]]];subst input.
   destruct(ScanCompleteLineLocal.line pre no_newline)as[[record same]|[tag[r[outside same]]]];
   rewrite same in accepted;[|discriminate].
   inversion accepted;subst;exists pre;auto.
 - exfalso;eapply no_newline_not_complete;eauto.
Qed.
End ScanLineConsumed.
Print Assumptions ScanLineConsumed.complete_prefix.
