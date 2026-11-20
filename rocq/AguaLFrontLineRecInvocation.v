(** Constructed full actual line_rec invocation and deterministic six-word
    result model. All callee execution contracts are separate proof obligations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontLineRecCode AguaLFrontLineRecLoop.
Import ListNotations X64Words AguaL AguaLFrontLineRecCode AguaLFrontLineRecLoop.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRecInvocation.
Definition lineRecInitial m index:=setLoc(State m(localsInit[index]))1(W 1).
Definition lineRecValue readers m index:=match lineRecFuel lineRecCount readers(lineRecInitial m index)with
 |Some(values,_)=>values|None=>lineRecError end.
Local Opaque word byte U W lineRecCount exec lineRecFuel.
Lemma line_rec_value_model readers m index:
 Z.of_nat(List.length(bytes m 243))<wordModulus->
 exists last,lineRecFuel lineRecCount readers(lineRecInitial m index)=Some(lineRecValue readers m index,last).
Proof.
 intro Size;destruct(line_rec_loop_total lineRecCount readers m(lineRecInitial m index)Size eq_refl
 (line_count_enough _))as[values[last Model]].
 exists last;unfold lineRecValue;rewrite Model;reflexivity.
Qed.
Theorem line_rec_complete p readers m budget fuel name s index:
 lookup p name=Some exactLineRec->LineRecBudgetCalls p readers m budget->heap s=m->
 Z.of_nat(List.length(bytes m 243))<wordModulus->(lineRecCount+budget<=fuel)%nat->
 invoke p(exec p fuel)name[index]s=Ok(lineRecValue readers m index,s).
Proof.
 intros Lookup Calls Heap Size Enough.
 destruct(line_rec_value_model readers m index Size)as[last Model].
 pose proof(line_rec_loop_complete p readers m budget lineRecCount fuel(lineRecInitial m index)
 (lineRecValue readers m index)last Calls eq_refl Enough Model)as Loop.
 pose proof(line_rec_loop_heap _ _ _ _ _ Model)as Memory;change(heap last=m)in Memory.
 destruct fuel as[|fuel];[pose proof(line_count_enough(lineRecInitial m index));lia|].
 unfold invoke;rewrite Lookup.
 change(bind(step p(exec p fuel)lineRecBody(State(heap s)(localsInit[index])))
 (fun result=>let '(signal,final):=result in Ok(retVal signal,State(heap final)(locals s)))=
 Ok(lineRecValue readers m index,s)).
 unfold lineRecBody;cbn[step evalE bind];rewrite Heap.
 change(step p(exec p fuel)lineRecLoop(lineRecInitial m index)=Ok(Returned(lineRecValue readers m index),last))in Loop.
 unfold lineRecInitial in Loop.
 rewrite Loop;cbn[bind retVal];rewrite Memory,<-Heap;destruct s;reflexivity.
Qed.
End AguaLFrontLineRecInvocation.
Print Assumptions AguaLFrontLineRecInvocation.line_rec_complete.
