(** Full declaration-validator invocation, including malformed opening bytes,
    finite loop execution, the computed result and complete caller restoration. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteGuard AguaLFrontDeclCode AguaLFrontDeclRead
 AguaLFrontDeclLoop AguaLFrontDeclTotal AguaLFrontDeclProgress.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteGuard AguaLFrontDeclCode AguaLFrontDeclRead
 AguaLFrontDeclLoop AguaLFrontDeclTotal AguaLFrontDeclProgress.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclInvocation.
Definition declInitial m index:=setLoc(setLoc(State m(localsInit[index]))0(add index(W 1)))1(W 1).
Definition declCount m index:=Datatypes.S(declRemaining(declInitial m index)).
Definition declInvokeFuel m index budget:=Datatypes.S(declCount m index+budget).
Definition declValue read fields required m index:=
 if byteGuardValue m index(W 123)then
 match declLoopFuel(declCount m index)read fields required(declInitial m index)with
 |Some(values,last)=>values|None=>[W 0]end else[W 0].
Local Opaque word U W add byteGuardValue declRemaining.
Theorem decl_complete p name memberName fields required read budget s index:
 lookup p name=Some(exactDecl memberName fields required)->
 DeclCalls p memberName fields read(heap s)budget->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->DeclSlotProgress read fields(heap s)->
 invoke p(exec p(declInvokeFuel(heap s)index budget))name[index]s=
 Ok(declValue read fields required(heap s)index,s).
Proof.
 intros Lookup Calls Size Slot;unfold invoke;rewrite Lookup.
 unfold declInvokeFuel;change(bind(step p(exec p(declCount(heap s)index+budget))
 (declBody memberName fields required)(State(heap s)(localsInit[index])))
 (fun result=>let '(q,last):=result in Ok(retVal q,State(heap last)(locals s)))=
 Ok(declValue read fields required(heap s)index,s)).
 unfold declBody;cbn[step];rewrite byte_guard_complete.
 change(byteGuardValue(heap(State(heap s)(localsInit[index])))(locals(State(heap s)(localsInit[index]))0)(W 123))
 with(byteGuardValue(heap s)index(W 123)).
 unfold declValue;destruct(byteGuardValue(heap s)index(W 123))eqn:Open;cbn[bind].
 - cbn[step evalE bind];change(bind(bind(step p(exec p(declCount(heap s)index+budget))
   (declLoop memberName fields required)(declInitial(heap s)index))
   (fun result=>let '(q,last):=result in match q with Normal=>step p(exec p(declCount(heap s)index+budget))declFail last
   |_=>Ok(q,last)end))
   (fun result=>let '(q,last):=result in Ok(retVal q,State(heap last)(locals s)))=
   Ok(match declLoopFuel(declCount(heap s)index)read fields required(declInitial(heap s)index)with
      |Some(values,_)=>values|None=>[W 0]end,s)).
   destruct(decl_loop_total(declCount(heap s)index)read fields required(heap s)(declInitial(heap s)index)
    Size Slot eq_refl ltac:(unfold declCount;lia))as[values[last Model]].
   pose proof(decl_loop_complete p memberName fields required read(heap s)budget
    (declCount(heap s)index)(Datatypes.S(declCount(heap s)index+budget))
    (declInitial(heap s)index)values last Calls eq_refl ltac:(lia)Model)as Run.
   change(step p(exec p(declCount(heap s)index+budget))(declLoop memberName fields required)(declInitial(heap s)index)=Ok(Returned values,last))in Run.
   rewrite Run,Model;cbn[bind retVal];pose proof(decl_loop_heap _ _ _ _ _ _ _ Model)as Heap.
   cbn[declInitial setLoc heap]in Heap;rewrite Heap;destruct s;reflexivity.
 - rewrite decl_fail;cbn[bind retVal];destruct s;reflexivity.
Qed.
End AguaLFrontDeclInvocation.
Print Assumptions AguaLFrontDeclInvocation.decl_complete.
