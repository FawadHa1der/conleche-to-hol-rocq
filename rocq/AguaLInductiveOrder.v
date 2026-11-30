(** Complete original vi_order allocation and nested traversal. Every output
    cell contains the corresponding selected source constructor's physical
    record address, while all original parsed inputs remain protected. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes Frontend ExportC X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted
 AguaLFrontTenSourceState AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveVectorOwnership AguaLFrontInductiveTypeVector
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkReady AguaLFrontInductiveOrderCode AguaLFrontInductiveOrderPositions AguaLFrontInductiveOrderMemory
 AguaLFrontInductiveOrderProtected AguaLFrontInductiveOrderResult AguaLFrontInductiveOrderCtorContract AguaLInductiveOrderGo.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted
 AguaLFrontTenSourceState AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveVectorOwnership AguaLFrontInductiveTypeVector
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkReady AguaLFrontInductiveOrderCode AguaLFrontInductiveOrderPositions AguaLFrontInductiveOrderMemory
 AguaLFrontInductiveOrderProtected AguaLFrontInductiveOrderResult AguaLFrontInductiveOrderCtorContract AguaLInductiveOrderGo.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLInductiveOrder.
Local Opaque U W add mul eqb ld64 exec invoke.
Theorem inductive_order p names levels lists graph persistent scratch params budget nameBase ctorNames ctorBase records handles nameHandles levelHandles raw
 typeBase types ownerBase owners flatBase listed:
 lookup p "vi_order"=Some exactViOrder->lookup p "vi_order_go"=Some exactViOrderGo->lookup p "vi_order_in"=Some exactViOrderIn->
 lookup p "ifl_alloc"=Some(exactWorkAlloc 71)->
 forall fuel s returned final,
 (forall output,OrderCtorCorrect p(ExportC.stateLk raw)params budget nameBase ctorNames ctorBase records(heap s)output)->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->WorkReady(heap s)71->
 TypeVector(heap s)typeBase types->NameVector(heap s)ownerBase owners->VectorOwned(heap s)ownerBase(List.length owners)->
 NameVector(heap s)flatBase(List.concat listed)->VectorOwned(heap s)flatBase(List.length(List.concat listed))->
 Forall2(fun record values=>List.length(typeCtors record)=List.length values)types listed->
 List.length owners=List.length types->List.length(List.concat listed)=List.length ctorNames->
 Z.of_nat(List.length types)<wordModulus->Z.of_nat(List.length ctorNames)<wordModulus->
 invoke p(exec p fuel)"vi_order"[typeBase;W(Z.of_nat(List.length types));ownerBase;flatBase;nameBase;ctorBase;W(Z.of_nat(List.length ctorNames));budget;W(Z.of_nat params)]s=Ok(returned,final)->
 locals final=locals s/\exists output ordered pointers,returned=[output]/\OrderProtected(heap s)(heap final)output(List.length ctorNames)/\
 ExportC.orderCtors(ExportC.stateLk raw)params ctorNames records owners listed=inr ordered/\
 Forall2(CtorPointer ctorBase records)pointers ordered/\OrderPrefix(heap final)output pointers/\List.length pointers=List.length ctorNames.
Proof.
 intros Lookup GoLookup InnerLookup AllocLookup fuel s returned final Check State Ready Types Owners OwnersOwned Flat FlatOwned Counts OwnerCount FlatCount TypeBound CountBound Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactViOrder)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 change(step p(exec p fuel)viOrderBody(AguaL.State(heap s)(localsInit[typeBase;W(Z.of_nat(List.length types));ownerBase;flatBase;nameBase;ctorBase;W(Z.of_nat(List.length ctorNames));budget;W(Z.of_nat params)]))=Ok(signal,last))in Body.
 set(initial:=AguaL.State(heap s)(localsInit[typeBase;W(Z.of_nat(List.length types));ownerBase;flatBase;nameBase;ctorBase;W(Z.of_nat(List.length ctorNames));budget;W(Z.of_nat params)]))in *.
 unfold viOrderBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth]in Body.
 destruct(invoke p(exec p fuel)"ifl_alloc"[W(Z.of_nat(List.length ctorNames))]initial)as[[allocatedValues allocated]|error]eqn:Allocate;cbn[bind]in Body;[|discriminate].
 destruct(work_alloc_ready_execution p fuel "ifl_alloc" 71 initial(W(Z.of_nat(List.length ctorNames)))allocatedValues allocated AllocLookup Ready Allocate)
  as[AllocateLocals[output[AllocateValues[Base[Header[Ready'[Frame Prefix]]]]]]];subst allocatedValues.
 cbn[initial heap]in Base,Header,Frame,Prefix.
 assert(Protected:OrderProtected(heap s)(heap allocated)output(List.length ctorNames))
  by(exact(order_protected_allocated _ _ _ _ CountBound Ready' Base Header Frame Prefix)).
 assert(Empty:OrderPrefix(heap allocated)output[])by(intros index value Found;destruct index;discriminate).
 cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body;rewrite AllocateLocals in Body;cbn[initial heap locals localsInit nth]in Body.
 match type of Body with context[invoke ?program ?continuation "vi_order_go" ?args ?state]=>
  destruct(invoke program continuation "vi_order_go" args state)as[[values after]|error]eqn:Call end;cbn[bind]in Body;[|discriminate].
 match type of Call with invoke _ _ _ _ ?state=_=>
  destruct(inductive_order_go p names levels lists graph persistent scratch(heap s)output params budget nameBase ctorNames ctorBase records handles nameHandles levelHandles raw
   typeBase types ownerBase owners flatBase listed GoLookup InnerLookup(Check output)State Types Owners OwnersOwned Flat FlatOwned Counts OwnerCount FlatCount TypeBound CountBound
   fuel state 0[]values after ltac:(lia)Protected Empty ltac:(reflexivity)Call)
   as[AfterLocals[Values[AfterProtected[ordered[pointers[Ordered[Pointers[AfterPrefix Length]]]]]]]]
 end;subst values.
 cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body;rewrite AfterLocals in Body;cbn[setLoc heap locals Nat.eqb]in Body;try rewrite AllocateLocals in Body;cbn[initial heap locals localsInit nth]in Body.
 injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
 split;[reflexivity|exists output,ordered,pointers;split;[exact Returned|split;[exact AfterProtected|split;[exact Ordered|split;[exact Pointers|split;[exact AfterPrefix|]]]]]].
 cbn[skipn]in Length;rewrite FlatCount in Length;exact Length.
Qed.
End AguaLInductiveOrder.
Print Assumptions AguaLInductiveOrder.inductive_order.
