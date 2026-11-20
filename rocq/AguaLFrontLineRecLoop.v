(** Finite actual line_rec loop execution from derived strict cursor progress.
    The budget is semantic fuel, not a native stack or elapsed-time claim. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontLineRecCode AguaLFrontLineRecDispatch
 AguaLFrontLineRecIteration AguaLFrontLineRecProgress.
Import ListNotations X64Words AguaL AguaLFrontLineRecCode AguaLFrontLineRecDispatch
 AguaLFrontLineRecIteration AguaLFrontLineRecProgress.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRecLoop.
Definition LineRecBudgetCalls p readers m budget:=forall fuel,
 (budget<=fuel)%nat->LineRecCalls p(exec p fuel)readers m.
Fixpoint lineRecFuel count readers s:=match count with
 |O=>None
 |Datatypes.S count=>let '(q,next):=lineRecIterationModel readers s in
 match q with Normal=>lineRecFuel count readers next|Returned values=>Some(values,next)|Broke=>None end end.
Definition lineRecRemaining s:=Z.to_nat(wordModulus-U(locals s 0%nat)).
Definition lineRecCount:=Datatypes.S(Z.to_nat wordModulus).
Local Opaque word byte U W eqb lineRecIterationModel.
Theorem line_rec_loop_complete p readers m budget count fuel s values last:
 LineRecBudgetCalls p readers m budget->heap s=m->(count+budget<=fuel)%nat->
 lineRecFuel count readers s=Some(values,last)->exec p fuel lineRecLoop s=Ok(Returned values,last).
Proof.
 intro Calls;revert fuel s;induction count as[|count IH];intros fuel s Heap Enough Model;[discriminate|].
 destruct fuel as[|fuel];[lia|].
 assert(Iteration:step p(exec p fuel)lineRecIteration s=Ok(lineRecIterationModel readers s)).
 { apply line_rec_iteration;rewrite Heap;apply Calls;lia. }
 change(step p(exec p fuel)lineRecLoop s=Ok(Returned values,last)).
 unfold lineRecLoop;cbn[step evalC evalE evalCmp bind];rewrite eqb_refl;cbn[bind].
 rewrite Iteration;cbn[lineRecFuel]in Model.
 pose proof(line_iteration_heap readers s)as SameHeap.
 destruct(lineRecIterationModel readers s)as[q next];destruct q;cbn[bind]in *;try discriminate.
 - cbn in SameHeap;apply IH;[congruence|lia|exact Model].
 - inversion Model;reflexivity.
Qed.
Lemma line_rec_loop_heap count readers s values last:
 lineRecFuel count readers s=Some(values,last)->heap last=heap s.
Proof.
 revert s;induction count as[|count IH];intros s Model;[discriminate|].
 cbn[lineRecFuel]in Model;pose proof(line_iteration_heap readers s)as Frame.
 destruct(lineRecIterationModel readers s)as[q next];destruct q;try discriminate.
 - specialize(IH next Model);cbn in Frame;congruence.
 - inversion Model;subst;exact Frame.
Qed.
Lemma line_remaining_decreases s next:U(locals s 0%nat)<U(locals next 0%nat)->
 (lineRecRemaining next<lineRecRemaining s)%nat.
Proof.
 intro Progress;unfold lineRecRemaining;apply Z2Nat.inj_lt;
 pose proof(U_range(locals s 0%nat));pose proof(U_range(locals next 0%nat));lia.
Qed.
Theorem line_rec_loop_total count readers m s:
 Z.of_nat(List.length(bytes m 243))<wordModulus->heap s=m->
 (lineRecRemaining s<count)%nat->exists values last,lineRecFuel count readers s=Some(values,last).
Proof.
 intro Size;revert s;induction count as[|count IH];intros s Heap Enough;[lia|].
 cbn[lineRecFuel];pose proof(line_iteration_signal readers s)as Signal.
 pose proof(line_iteration_heap readers s)as SameHeap.
 destruct(lineRecIterationModel readers s)as[q next]eqn:Step;destruct q.
 - apply IH;[cbn in SameHeap;congruence|].
   pose proof(line_iteration_progress readers s next ltac:(rewrite Heap;exact Size)Step)as Progress.
   pose proof(line_remaining_decreases s next Progress);lia.
 - cbn in Signal;contradiction.
 - eauto.
Qed.
Lemma line_count_enough s:(lineRecRemaining s<lineRecCount)%nat.
Proof.
 unfold lineRecRemaining,lineRecCount;apply Nat.lt_succ_r, Z2Nat.inj_le;
 pose proof(U_range(locals s 0%nat));unfold wordModulus in *;lia.
Qed.
End AguaLFrontLineRecLoop.
Print Assumptions AguaLFrontLineRecLoop.line_rec_loop_total.
Print Assumptions AguaLFrontLineRecLoop.line_rec_loop_complete.
