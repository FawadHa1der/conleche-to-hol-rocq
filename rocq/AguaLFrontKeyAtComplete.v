(** Complete key_at invocation. Its unchecked first-byte load is justified
    separately from the length-sensitive reads of the chosen classifier. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontKeyReadBounds
 AguaLFrontKeyDecision AguaLFrontKeyDispatchCode AguaLFrontKeyDispatchExecution
 AguaLFrontKeyDispatchComplete.
Import ListNotations X64Words AguaL AguaLByteCommand AguaLFrontKeyReadBounds AguaLFrontKeyDecision
 AguaLFrontKeyDispatchCode AguaLFrontKeyDispatchExecution AguaLFrontKeyDispatchComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyAtComplete.
Local Opaque word byte U W B UB add eqb.
Theorem key_at_complete p fuel name groups s index count:
 lookup p name=Some(exactKeyAt groups) ->groupsReady p groups ->groupsBound groups ->
 U index+1<Z.of_nat(List.length(bytes(heap s)243)) ->
 U index+U count<Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name[index;count]s=
 Ok([keyAtValue groups(heap s)index count],s).
Proof.
 intros Lookup Ready Checked First Span.
 assert(Bound:0<=U(add index(W 1))<Z.of_nat(List.length(bytes(heap s)243))).
 { apply(offset_read_bound(State(heap s)(localsInit[index;count]))(W 1)1);[change(1<=1);lia|exact First]. }
 destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(add index(W 1)))Bound)as[b Read].
 set(initial:=setLoc(State(heap s)(localsInit[index;count]))2(W(UB b))).
 destruct(dispatch_complete p fuel groups initial Ready Checked Span)as[q[t Dispatch]].
 destruct(dispatch_success p(Datatypes.S fuel)groups initial q t Ready Dispatch)as[Signal Heap].
 subst q;unfold invoke;rewrite Lookup.
 change(bind(step p(exec p(Datatypes.S fuel))
  (Seq(Assign 2(Ld8 243(Binary X64CompilerBin.BAdd(Var 0)(Const(W 1)))))(dispatchCode groups))
  (State(heap s)(localsInit[index;count])))
  (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=
  Ok([keyAtValue groups(heap s)index count],s)).
 cbn[step evalE X64CompilerBin.evalBin bind locals heap localsInit nth].
 unfold ld8,mapResult,checked;rewrite Read;cbn[bind].
 change(setLoc(State(heap s)(localsInit[index;count]))2(W(UB b)))with initial.
 rewrite Dispatch;cbn[bind retVal];rewrite Heap.
 unfold keyAtValue,keyFirst,getD,initial;rewrite Read;
 cbn[setLoc locals heap localsInit nth Nat.eqb];destruct s;reflexivity.
Qed.
End AguaLFrontKeyAtComplete.
Print Assumptions AguaLFrontKeyAtComplete.key_at_complete.
