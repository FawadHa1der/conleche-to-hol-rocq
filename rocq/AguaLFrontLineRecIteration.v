(** Exact five-result next_member call, close/error branches, and continuing
    line_rec cursor update. No successful scanner execution is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontLineRecCode
 AguaLFrontLineRecClose AguaLFrontLineRecDispatch AguaLFrontLineRecDispatchPost AguaLFrontMemberTotal.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontLineRecCode
 AguaLFrontLineRecClose AguaLFrontLineRecDispatch AguaLFrontLineRecDispatchPost AguaLFrontMemberTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRecIteration.
Definition lineRecNext s:=setLoc(setLoc s 0(locals s 13%nat))1(W 0).
Definition lineRecContinueModel readers s:=let '(q,next):=lineRecDispatchModel readers s in
 match q with Normal=>(Normal,lineRecNext next)|_=>(q,next)end.
Definition lineRecAfterModel readers s:=if eqb(locals s 9%nat)(W 0)then(Returned lineRecError,s)else
 if eqb(locals s 9%nat)(W 1)then(Returned(lineRecCloseValue s),s)else lineRecContinueModel readers s.
Definition lineRecMemberState s:=setLocs s[9%nat;10%nat;1%nat;11%nat;12%nat]
 (nextMemberValue(heap s)(locals s 0%nat)(locals s 1%nat)).
Definition lineRecIterationModel readers s:=lineRecAfterModel readers(lineRecMemberState s).
Local Opaque word byte U W eqb lineRecDispatchModel lineRecCloseValue nextMemberValue.
Theorem line_rec_continue p call readers s:LineRecCalls p call readers(heap s)->
 step p call(Seq lineRecDispatch lineRecAdvance)s=Ok(lineRecContinueModel readers s).
Proof.
 intro Calls;unfold lineRecContinueModel;cbn[step];rewrite(line_rec_dispatch p call readers s Calls).
 destruct(lineRecDispatchModel readers s)as[q t];destruct q;
 cbn[bind lineRecAdvance step evalE setLoc locals Nat.eqb];reflexivity.
Qed.
Theorem line_rec_after p call readers s:LineRecCalls p call readers(heap s)->
 step p call lineRecAfter s=Ok(lineRecAfterModel readers s).
Proof.
 intro Calls;unfold lineRecAfter,lineRecAfterModel;cbn[step evalC evalE evalCmp bind].
 destruct(eqb(locals s 9%nat)(W 0));cbn[bind];[rewrite line_rec_fail;reflexivity|].
 cbn[step evalC evalE evalCmp bind];destruct(eqb(locals s 9%nat)(W 1));cbn[bind].
 - rewrite line_rec_close;reflexivity.
 - apply line_rec_continue;exact Calls.
Qed.
Lemma line_member_heap s:heap(lineRecMemberState s)=heap s.
Proof. reflexivity. Qed.
Theorem line_rec_iteration p call readers s:LineRecCalls p call readers(heap s)->
 step p call lineRecIteration s=Ok(lineRecIterationModel readers s).
Proof.
 intro Calls;unfold lineRecIteration;cbn[step evalArgs evalE bind];
 rewrite(line_member _ _ _ _ Calls s(locals s 0%nat)(locals s 1%nat)eq_refl);cbn[bind].
 apply line_rec_after;rewrite line_member_heap;exact Calls.
Qed.
Lemma line_iteration_heap readers s:heap(snd(lineRecIterationModel readers s))=heap s.
Proof.
 unfold lineRecIterationModel;rewrite <-(line_member_heap s);generalize(lineRecMemberState s);intro ready.
 unfold lineRecAfterModel;destruct(eqb(locals ready 9%nat)(W 0)),(eqb(locals ready 9%nat)(W 1));try reflexivity.
 unfold lineRecContinueModel;pose proof(proj1(line_dispatch_post readers ready))as Heap.
 destruct(lineRecDispatchModel readers ready)as[q next];destruct q;cbn[lineRecNext setLoc heap]in *;exact Heap.
Qed.
Lemma line_iteration_signal readers s:fst(lineRecIterationModel readers s)<>Broke.
Proof.
 unfold lineRecIterationModel;generalize(lineRecMemberState s);intro ready;unfold lineRecAfterModel.
 destruct(eqb(locals ready 9%nat)(W 0)),(eqb(locals ready 9%nat)(W 1));try discriminate.
 unfold lineRecContinueModel;pose proof(proj2(line_dispatch_post readers ready))as Signal.
 destruct(lineRecDispatchModel readers ready)as[q next];destruct q;cbn in *;congruence.
Qed.
End AguaLFrontLineRecIteration.
Print Assumptions AguaLFrontLineRecIteration.line_rec_iteration.
