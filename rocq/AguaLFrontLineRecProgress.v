(** Strict progress of the actual continuing line_rec iteration, using the
    already proved location of next_member and every branch's emitted guards. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontLineRecCode AguaLFrontLineRecDispatch
 AguaLFrontLineRecDispatchPost AguaLFrontLineRecIteration AguaLFrontMemberPosition AguaLFrontMemberTotal.
Import ListNotations X64Words AguaL AguaLFrontLineRecCode AguaLFrontLineRecDispatch
 AguaLFrontLineRecDispatchPost AguaLFrontLineRecIteration AguaLFrontMemberPosition AguaLFrontMemberTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRecProgress.
Local Opaque word byte U W eqb lineRecDispatchModel nextMemberValue.
Lemma line_member_first s:locals(lineRecMemberState s)9%nat=
 hd(W 0)(nextMemberValue(heap s)(locals s 0%nat)(locals s 1%nat)).
Proof. reflexivity. Qed.
Lemma line_member_position s:locals(lineRecMemberState s)10%nat=
 hd(W 0)(tl(nextMemberValue(heap s)(locals s 0%nat)(locals s 1%nat))).
Proof. reflexivity. Qed.
Theorem line_iteration_progress readers s last:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->
 lineRecIterationModel readers s=(Normal,last)->U(locals s 0%nat)<U(locals last 0%nat).
Proof.
 intro Size;unfold lineRecIterationModel,lineRecAfterModel.
 destruct(eqb(locals(lineRecMemberState s)9%nat)(W 0))eqn:Good;[discriminate|].
 destruct(eqb(locals(lineRecMemberState s)9%nat)(W 1));[discriminate|].
 unfold lineRecContinueModel;pose proof(proj2(line_dispatch_post readers(lineRecMemberState s)))as Progress.
 destruct(lineRecDispatchModel readers(lineRecMemberState s))as[q next];
 destruct q;intro Model;try discriminate;inversion Model;subst last.
 rewrite line_member_first in Good;apply eqb_false in Good.
 pose proof(member_value_located(heap s)(locals s 0%nat)(locals s 1%nat)Size Good)as Position.
 cbn[fst snd]in Progress;rewrite line_member_position in Progress;cbn[lineRecNext setLoc locals Nat.eqb];lia.
Qed.
End AguaLFrontLineRecProgress.
Print Assumptions AguaLFrontLineRecProgress.line_iteration_progress.
