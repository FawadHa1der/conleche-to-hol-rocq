(** Full finite invocation of each exact object-list template, including
    nonopening bytes, input exhaustion, nested failure and caller restoration. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFuel AguaLFrontByteGuard AguaLFrontObjectListCode
 AguaLFrontObjectListIteration AguaLFrontObjectListLoop AguaLFrontDeclTotal AguaLFrontDeclResult AguaLFrontDeclUniform.
Import ListNotations X64Words AguaL AguaLFuel AguaLFrontByteGuard AguaLFrontObjectListCode
 AguaLFrontObjectListIteration AguaLFrontObjectListLoop AguaLFrontDeclTotal AguaLFrontDeclResult AguaLFrontDeclUniform.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontObjectListInvocation.
Definition objectListInitial m index:=setLoc(setLoc(State m(localsInit[index]))0(add index(W 1)))2(W 1).
Definition objectListCount m index:=Datatypes.S(declRemaining(objectListInitial m index)).
Definition objectListInvokeFuel m index budget:=Datatypes.S(objectListCount m index+budget).
Definition objectListValue value m index:=if byteGuardValue m index(W 91)then
 match objectListFuel(objectListCount m index)value(objectListInitial m index)with
 |Some(Returned values,_)=>hd(W 0)values|_=>W 0 end else W 0.
Local Opaque word U W add byteGuardValue declRemaining.
Theorem object_list_complete p name child value budget s index:
 lookup p name=Some(exactObjectList child)->ObjectListCalls p child value(heap s)budget->
 invoke p(exec p(objectListInvokeFuel(heap s)index budget))name[index]s=
 Ok([objectListValue value(heap s)index],s).
Proof.
 intros Lookup Calls;unfold invoke;rewrite Lookup;unfold objectListInvokeFuel.
 change(bind(step p(exec p(objectListCount(heap s)index+budget))(objectListBody child)(State(heap s)(localsInit[index])))
 (fun result=>let '(q,last):=result in Ok(retVal q,State(heap last)(locals s)))=
 Ok([objectListValue value(heap s)index],s)).
 unfold objectListBody;cbn[step];rewrite byte_guard_complete.
 change(byteGuardValue(heap(State(heap s)(localsInit[index])))(locals(State(heap s)(localsInit[index]))0)(W 91))
 with(byteGuardValue(heap s)index(W 91)).
 unfold objectListValue;destruct(byteGuardValue(heap s)index(W 91));cbn[bind].
 - cbn[objectListIncrement step evalE bind];
   change(bind(bind(step p(exec p(objectListCount(heap s)index+budget))(objectListLoop child)(objectListInitial(heap s)index))
   (fun result=>let '(q,last):=result in match q with Normal=>step p(exec p(objectListCount(heap s)index+budget))objectListFail last
   |_=>Ok(q,last)end))
   (fun result=>let '(q,last):=result in Ok(retVal q,State(heap last)(locals s)))=
   Ok([match objectListFuel(objectListCount(heap s)index)value(objectListInitial(heap s)index)with
   |Some(Returned values,_)=>hd(W 0)values|_=>W 0 end],s)).
   destruct(object_list_total(objectListCount(heap s)index)value(objectListInitial(heap s)index)
    ltac:(unfold objectListCount;lia))as[q[last Model]].
   pose proof(object_list_loop_complete p child value(heap s)budget(objectListCount(heap s)index)
    (Datatypes.S(objectListCount(heap s)index+budget))(objectListInitial(heap s)index)q last Calls eq_refl ltac:(lia)Model)as Run.
   change(step p(exec p(objectListCount(heap s)index+budget))(objectListLoop child)(objectListInitial(heap s)index)=Ok(q,last))in Run.
   pose proof(object_list_loop_heap _ _ _ _ _ Model)as Heap;cbn[objectListInitial setLoc heap]in Heap.
   pose proof(object_list_loop_signal _ _ _ _ _ Model)as Signal.
   rewrite Run,Model;destruct q;cbn[bind retVal];try contradiction.
   + rewrite object_list_fail;cbn[bind retVal];rewrite Heap;destruct s;reflexivity.
   + pose proof(object_list_loop_result _ _ _ _ _ Model)as Single;unfold oneWord in Single;
     rewrite Heap,Single;destruct s;reflexivity.
 - rewrite object_list_fail;cbn[bind retVal];destruct s;reflexivity.
Qed.
Local Transparent declRemaining.
Lemma object_list_fuel_bound m index budget:(objectListInvokeFuel m index budget<=declUniformFuel budget)%nat.
Proof.
 unfold objectListInvokeFuel,objectListCount,declUniformFuel.
 assert(Bound:(declRemaining(objectListInitial m index)<=Z.to_nat wordModulus)%nat).
 { unfold declRemaining;apply Z2Nat.inj_le;pose proof(U_range(locals(objectListInitial m index)0%nat));unfold wordModulus in *;lia. }
 lia.
Qed.
Theorem object_list_uniform p name child value budget fuel s index:
 lookup p name=Some(exactObjectList child)->ObjectListCalls p child value(heap s)budget->
 (declUniformFuel budget<=fuel)%nat->
 invoke p(exec p fuel)name[index]s=Ok([objectListValue value(heap s)index],s).
Proof.
 intros Lookup Calls Enough;eapply invoke_extends;[|apply(object_list_complete p name child value budget s index Lookup Calls)].
 intros c initial result Run;eapply exec_success_more;[|exact Run];pose proof(object_list_fuel_bound(heap s)index budget);lia.
Qed.
End AguaLFrontObjectListInvocation.
Print Assumptions AguaLFrontObjectListInvocation.object_list_uniform.
