(** Total finite execution of the actual object-list loop, including input
    exhaustion. Every nested child call is executed at its uniform budget. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontObjectListCode AguaLFrontObjectListIteration AguaLFrontObjectListProgress
 AguaLFrontDeclTotal AguaLFrontDeclResult.
Import ListNotations X64Words AguaL AguaLFrontObjectListCode AguaLFrontObjectListIteration AguaLFrontObjectListProgress
 AguaLFrontDeclTotal AguaLFrontDeclResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontObjectListLoop.
Definition ObjectListCalls p child value m budget:=forall fuel s index,
 (budget<=fuel)%nat->heap s=m->invoke p(exec p fuel)child[index]s=Ok([value m index],s).
Fixpoint objectListFuel count value s:=match count with
 |O=>None
 |Datatypes.S count=>if U(locals s 0%nat)<?U(len8(heap s)243)then
 let '(q,next):=objectListIterationModel value s in
 match q with Normal=>objectListFuel count value next|Returned values=>Some(Returned values,next)|Broke=>None end
 else Some(Normal,s)end.
Local Opaque word U W objectListIterationModel declRemaining.
Theorem object_list_total count value s:
 (declRemaining s<count)%nat->exists q last,objectListFuel count value s=Some(q,last).
Proof.
 revert s;induction count as[|count IH];intros s Enough;[lia|].
 cbn[objectListFuel];destruct(U(locals s 0%nat)<?U(len8(heap s)243))eqn:Inside;[|eauto].
 apply Z.ltb_lt in Inside;pose proof(object_list_signal value s)as Signal.
 destruct(objectListIterationModel value s)as[q next]eqn:Step;destruct q.
 - apply IH;pose proof(object_list_progress value s next Inside Step)as Progress.
   pose proof(decl_remaining_decreases s next Progress);lia.
 - cbn in Signal;contradiction.
 - eauto.
Qed.
Theorem object_list_loop_complete p child value m budget count fuel s q last:
 ObjectListCalls p child value m budget->heap s=m->(count+budget<=fuel)%nat->
 objectListFuel count value s=Some(q,last)->exec p fuel(objectListLoop child)s=Ok(q,last).
Proof.
 intros Calls;revert fuel s;induction count as[|count IH];intros fuel s Heap Enough Model;[discriminate|].
 destruct fuel as[|fuel];[lia|].
 change(step p(exec p fuel)(objectListLoop child)s=Ok(q,last));unfold objectListLoop.
 cbn[step evalC evalE evalCmp bind];cbn[objectListFuel]in Model.
 destruct(U(locals s 0%nat)<?U(len8(heap s)243))eqn:Inside;cbn[bind];[|inversion Model;reflexivity].
 apply Z.ltb_lt in Inside.
 rewrite(object_list_iteration p(exec p fuel)child value s Inside ltac:(
   intros t index Same;rewrite Heap;apply Calls;[lia|congruence])).
 pose proof(object_list_heap value s)as SameHeap.
 destruct(objectListIterationModel value s)as[r next];destruct r;cbn[bind];try discriminate.
 - apply IH;[cbn in SameHeap;congruence|lia|exact Model].
 - inversion Model;reflexivity.
Qed.
Lemma object_list_loop_heap count value s q last:
 objectListFuel count value s=Some(q,last)->heap last=heap s.
Proof.
 revert s;induction count as[|count IH];intros s Model;[discriminate|].
 cbn[objectListFuel]in Model;destruct(U(locals s 0%nat)<?U(len8(heap s)243));[|inversion Model;reflexivity].
 pose proof(object_list_heap value s)as Heap;destruct(objectListIterationModel value s)as[r next];destruct r;try discriminate.
 - specialize(IH next Model);cbn in Heap;congruence.
 - inversion Model;subst;exact Heap.
Qed.
Lemma object_list_loop_signal count value s q last:
 objectListFuel count value s=Some(q,last)->q<>Broke.
Proof.
 revert s;induction count as[|count IH];intros s Model;[discriminate|].
 cbn[objectListFuel]in Model;destruct(U(locals s 0%nat)<?U(len8(heap s)243));[|inversion Model;discriminate].
 destruct(objectListIterationModel value s)as[r next];destruct r;try discriminate.
 - eapply IH;exact Model.
 - inversion Model;discriminate.
Qed.
Lemma object_list_loop_result count value s values last:
 objectListFuel count value s=Some(Returned values,last)->oneWord values.
Proof.
 revert s;induction count as[|count IH];intros s Model;[discriminate|].
 cbn[objectListFuel]in Model;destruct(U(locals s 0%nat)<?U(len8(heap s)243));[|discriminate].
 destruct(objectListIterationModel value s)as[r next]eqn:Step;destruct r;try discriminate.
 - eapply IH;exact Model.
 - inversion Model;subst;eapply object_list_result;exact Step.
Qed.
End AguaLFrontObjectListLoop.
Print Assumptions AguaLFrontObjectListLoop.object_list_loop_complete.
