(** Finite declaration-loop termination from strict progress in the actual
    bounded word cursor. No successful loop execution is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclLoop AguaLFrontDeclIteration AguaLFrontDeclProgress.
Import ListNotations X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclLoop AguaLFrontDeclIteration AguaLFrontDeclProgress.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclTotal.
Definition declRemaining s:=Z.to_nat(wordModulus-U(locals s 0%nat)).
Local Opaque word U W declIterationModel.
Lemma decl_remaining_decreases s next:U(locals s 0%nat)<U(locals next 0%nat)->
 (declRemaining next<declRemaining s)%nat.
Proof.
 intro Progress;unfold declRemaining;apply Z2Nat.inj_lt;
 pose proof(U_range(locals s 0%nat));pose proof(U_range(locals next 0%nat));lia.
Qed.
Theorem decl_loop_total count read fields required m s:
 Z.of_nat(List.length(bytes m 243))<wordModulus->DeclSlotProgress read fields m->heap s=m->
 (declRemaining s<count)%nat->exists values last,declLoopFuel count read fields required s=Some(values,last).
Proof.
 intros Size Slot;revert s;induction count as[|count IH];intros s Heap Enough;[lia|].
 cbn[declLoopFuel];pose proof(decl_iteration_signal read fields required s)as Signal.
 pose proof(decl_iteration_heap read fields required s)as SameHeap.
 destruct(declIterationModel read fields required s)as[q next]eqn:Step;destruct q.
 - apply IH;[cbn in SameHeap;congruence|].
   pose proof(decl_iteration_progress read fields required s next ltac:(rewrite Heap;exact Size)
    ltac:(rewrite Heap;exact Slot)Step)as Progress.
   pose proof(decl_remaining_decreases s next Progress);lia.
 - cbn in Signal;contradiction.
 - eauto.
Qed.
Theorem decl_loop_finite p memberName fields required read m budget s:
 DeclCalls p memberName fields read m budget->
 Z.of_nat(List.length(bytes m 243))<wordModulus->DeclSlotProgress read fields m->heap s=m->
 exists values last,
 exec p(Datatypes.S(declRemaining s)+budget)%nat(declLoop memberName fields required)s=Ok(Returned values,last) /\heap last=m.
Proof.
 intros Calls Size Slot Heap;destruct(decl_loop_total(Datatypes.S(declRemaining s))read fields required m s Size Slot Heap ltac:(lia))as[values[last Model]].
 exists values,last;split.
 - eapply decl_loop_complete with(count:=Datatypes.S(declRemaining s));[exact Calls|exact Heap|lia|exact Model].
 - pose proof(decl_loop_heap _ _ _ _ _ _ _ Model);congruence.
Qed.
End AguaLFrontDeclTotal.
Print Assumptions AguaLFrontDeclTotal.decl_loop_finite.
