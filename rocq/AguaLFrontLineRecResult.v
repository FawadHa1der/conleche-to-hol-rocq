(** Every actual line_rec result has six words; a nonzero endpoint lies
    strictly after the original cursor and inside the physical input. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontLineRecCode AguaLFrontLineRecClose
 AguaLFrontLineRecDispatch AguaLFrontLineRecDispatchPost AguaLFrontLineRecIteration
 AguaLFrontLineRecProgress AguaLFrontLineRecLoop AguaLFrontLineRecInvocation AguaLFrontMemberPosition AguaLFrontMemberTotal.
Import ListNotations X64Words AguaL AguaLFrontLineRecCode AguaLFrontLineRecClose
 AguaLFrontLineRecDispatch AguaLFrontLineRecDispatchPost AguaLFrontLineRecIteration
 AguaLFrontLineRecProgress AguaLFrontLineRecLoop AguaLFrontLineRecInvocation AguaLFrontMemberPosition AguaLFrontMemberTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRecResult.
Definition LineRecResult m index values:=List.length values=6%nat /\
 (hd(W 0)values<>W 0->U index<U(hd(W 0)values)<=Z.of_nat(List.length(bytes m 243))).
Local Opaque word byte U W eqb add lineRecDispatchModel nextMemberValue lineRecCount.
Lemma line_error_result m index:LineRecResult m index lineRecError.
Proof. split;[reflexivity|intro H;exfalso;apply H;reflexivity]. Qed.
Lemma line_close_shape s:List.length(lineRecCloseValue s)=6%nat /\
 (hd(W 0)(lineRecCloseValue s)=W 0 \/hd(W 0)(lineRecCloseValue s)=add(locals s 10%nat)(W 1)).
Proof.
 unfold lineRecCloseValue;repeat match goal with|-context[if ?test then _ else _]=>destruct test end;
 split;try reflexivity;first[left;reflexivity|right;reflexivity].
Qed.
Theorem line_iteration_result readers s values last:
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->
 lineRecIterationModel readers s=(Returned values,last)->LineRecResult(heap s)(locals s 0%nat)values.
Proof.
 intro Size;unfold lineRecIterationModel,lineRecAfterModel.
 destruct(eqb(locals(lineRecMemberState s)9%nat)(W 0))eqn:Good.
 - intro Model;inversion Model;subst;apply line_error_result.
 - destruct(eqb(locals(lineRecMemberState s)9%nat)(W 1)).
   + intro Model;inversion Model;subst values last.
     destruct(line_close_shape(lineRecMemberState s))as[Length[Zero|End]].
     * split;[exact Length|congruence].
     * split;[exact Length|intro Nonzero;rewrite End].
       rewrite line_member_first in Good;apply eqb_false in Good.
       pose proof(member_value_located(heap s)(locals s 0%nat)(locals s 1%nat)Size Good)as Bound.
       rewrite line_member_position,add_unsigned;change(U(W 1))with 1.
       rewrite Z.mod_small;pose proof(U_range(locals s 0%nat));lia.
   + unfold lineRecContinueModel;pose proof(proj2(line_dispatch_post readers(lineRecMemberState s)))as Post.
     destruct(lineRecDispatchModel readers(lineRecMemberState s))as[q next];destruct q;
     intro Model;try discriminate;inversion Model;subst;cbn in Post;subst;apply line_error_result.
Qed.
Theorem line_loop_result count readers m s values last:
 Z.of_nat(List.length(bytes m 243))<wordModulus->heap s=m->
 lineRecFuel count readers s=Some(values,last)->LineRecResult m(locals s 0%nat)values.
Proof.
 intros Size;revert s;induction count as[|count IH];intros s Heap Model;[discriminate|].
 cbn[lineRecFuel]in Model;pose proof(line_iteration_heap readers s)as SameHeap.
 destruct(lineRecIterationModel readers s)as[q next]eqn:Step;destruct q;try discriminate.
 - specialize(IH next ltac:(cbn in SameHeap;congruence)Model).
   pose proof(line_iteration_progress readers s next ltac:(rewrite Heap;exact Size)Step)as Progress.
   destruct IH as[Length Bound];split;[exact Length|intro Nonzero;specialize(Bound Nonzero);lia].
 - inversion Model;subst values last;eapply line_iteration_result in Step;[rewrite Heap in Step;exact Step|rewrite Heap;exact Size].
Qed.
Theorem line_value_result readers m index:
 Z.of_nat(List.length(bytes m 243))<wordModulus->LineRecResult m index(lineRecValue readers m index).
Proof.
 intro Size;destruct(line_rec_value_model readers m index Size)as[last Model].
 exact(line_loop_result lineRecCount readers m(lineRecInitial m index)(lineRecValue readers m index)last Size eq_refl Model).
Qed.
End AguaLFrontLineRecResult.
Print Assumptions AguaLFrontLineRecResult.line_value_result.
