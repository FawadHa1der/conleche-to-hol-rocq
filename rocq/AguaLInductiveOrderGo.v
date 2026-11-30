(** Complete original outer constructor-ordering loop. Its global position is
    the exact flattened prefix length, and each type's selected pointers are
    composed in the same order as the source orderCtors function. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes Frontend ExportC X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLFrontIdGet
 AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLFrontDeclMeaningFrame AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveVectorOwnership
 AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeVector AguaLFrontInductiveRecTraversalSource AguaLFrontInductiveMapSource
 AguaLFrontInductiveOrderCode AguaLFrontInductiveOrderPositions AguaLFrontInductiveOrderListings AguaLFrontInductiveOrderMemory AguaLFrontInductiveOrderProtected AguaLFrontInductiveOrderInputs
 AguaLFrontInductiveOrderResult AguaLFrontInductiveOrderCtorContract AguaLFrontInductiveNestedSource AguaLInductiveTelescope AguaLInductiveOrderIn.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLFrontIdGet
 AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLFrontDeclMeaningFrame AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveVectorOwnership
 AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeVector AguaLFrontInductiveRecTraversalSource AguaLFrontInductiveMapSource
 AguaLFrontInductiveOrderCode AguaLFrontInductiveOrderPositions AguaLFrontInductiveOrderListings AguaLFrontInductiveOrderMemory AguaLFrontInductiveOrderProtected AguaLFrontInductiveOrderInputs
 AguaLFrontInductiveOrderResult AguaLFrontInductiveOrderCtorContract AguaLFrontInductiveNestedSource AguaLInductiveTelescope AguaLInductiveOrderIn.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLInductiveOrderGo.
Definition orderGoArgs typeBase typeCount ownerBase flatBase nameBase ctorBase count budget params output index position:=
 [typeBase;W(Z.of_nat typeCount);ownerBase;flatBase;nameBase;ctorBase;W(Z.of_nat count);budget;W(Z.of_nat params);output;W(Z.of_nat index);W(Z.of_nat position)].
Local Opaque U W add mul eqb ld64 exec invoke.
Theorem inductive_order_go p names levels lists graph persistent scratch original output params budget nameBase ctorNames ctorBase records handles nameHandles levelHandles raw
 typeBase types ownerBase owners flatBase listed:
 lookup p "vi_order_go"=Some exactViOrderGo->lookup p "vi_order_in"=Some exactViOrderIn->
 OrderCtorCorrect p(ExportC.stateLk raw)params budget nameBase ctorNames ctorBase records original output->
 TenSourceState names levels lists graph persistent scratch original handles nameHandles levelHandles raw->
 TypeVector original typeBase types->NameVector original ownerBase owners->VectorOwned original ownerBase(List.length owners)->
 NameVector original flatBase(List.concat listed)->VectorOwned original flatBase(List.length(List.concat listed))->
 Forall2(fun record values=>List.length(typeCtors record)=List.length values)types listed->
 List.length owners=List.length types->List.length(List.concat listed)=List.length ctorNames->
 Z.of_nat(List.length types)<wordModulus->Z.of_nat(List.length ctorNames)<wordModulus->
 forall fuel s index prefix returned final,
 (index<=List.length types)%nat->OrderProtected original(heap s)output(List.length ctorNames)->OrderPrefix(heap s)output prefix->
 List.length prefix=listedStart listed index->
 invoke p(exec p fuel)"vi_order_go"(orderGoArgs typeBase(List.length types)ownerBase flatBase nameBase ctorBase(List.length ctorNames)budget params output index(listedStart listed index))s=Ok(returned,final)->
 locals final=locals s/\returned=[W 0]/\OrderProtected original(heap final)output(List.length ctorNames)/\
 exists ordered pointers,ExportC.orderCtors(ExportC.stateLk raw)params ctorNames records(skipn index owners)(skipn index listed)=inr ordered/\
 Forall2(CtorPointer ctorBase records)pointers ordered/\OrderPrefix(heap final)output(prefix++pointers)/\List.length pointers=List.length(List.concat(skipn index listed)).
Proof.
 intros Lookup InnerLookup Check State Types Owners OwnersOwned Flat FlatOwned Counts OwnerCount FlatCount TypeBound CountBound.
 pose proof(paired_length _ _ _ Counts)as ListedCount.
 intros fuel;induction fuel as[|fuel IH];intros s index prefix returned final Index Protected Prefix PrefixLength Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - assert(IndexBound:Z.of_nat index<wordModulus)by lia.
   apply invoke_body with(fd:=exactViOrderGo)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   change(step p(exec p fuel)viOrderGoBody(AguaL.State(heap s)(localsInit(orderGoArgs typeBase(List.length types)ownerBase flatBase nameBase ctorBase(List.length ctorNames)budget params output index(listedStart listed index))))=Ok(signal,last))in Body.
   set(initial:=AguaL.State(heap s)(localsInit(orderGoArgs typeBase(List.length types)ownerBase flatBase nameBase ctorBase(List.length ctorNames)budget params output index(listedStart listed index))))in *.
   unfold viOrderGoBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial orderGoArgs heap locals localsInit nth]in Body.
   rewrite !U_W,!Z.mod_small in Body by lia.
   destruct(Z.leb(Z.of_nat(List.length types))(Z.of_nat index))eqn:Done;cbn[bind]in Body.
   + apply Z.leb_le in Done;injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[reflexivity|split;[exact Returned|split;[exact Protected|]]].
     exists[],[];rewrite(suffix_empty _ owners index ltac:(lia)),(suffix_empty _ listed index ltac:(lia)),app_nil_r.
     split;[reflexivity|split;[constructor|split;[exact Prefix|reflexivity]]].
   + apply Z.leb_gt in Done;destruct(nth_error types index)as[record|]eqn:Current;[|apply nth_error_None in Current;lia].
     destruct(paired_left_nth _ _ _ Counts index record Current)as[current[CurrentListed CurrentCount]].
     destruct(nth_error owners index)as[owner|]eqn:CurrentOwner;[|apply nth_error_None in CurrentOwner;lia].
     destruct(Types index record Current)as[Owned Stored].
     pose proof(Stored 1%nat ltac:(lia))as Ids;cbn[TypeFieldStored typeFieldValue typeFieldOffset]in Ids.
     destruct Ids as[pointer[Pointer[Count Vector]]];rewrite CurrentCount in Count.
     assert(CurrentState:TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw)
      by(exact(order_input_state names levels lists graph persistent scratch original(heap s)output(List.length ctorNames)handles nameHandles levelHandles raw Protected State)).
     assert(CurrentOwners:NameVector(heap s)ownerBase owners)
      by(exact(order_input_names names levels lists graph persistent scratch original(heap s)output(List.length ctorNames)handles nameHandles levelHandles raw ownerBase owners Protected State OwnersOwned Owners)).
     cbn[initial orderGoArgs heap locals localsInit nth]in Body;rewrite type_address_word in Body.
     destruct(ld64(heap s)(tier0 71)(add ownerBase(W(Z.of_nat index))))as[ownerHandle|error]eqn:ReadOwner;cbn[bind]in Body;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ ReadOwner)as OwnerWord.
     assert(OwnerNow:FrontNameMeaning(heap s)ownerHandle owner)by(rewrite <-OwnerWord;apply CurrentOwners;exact CurrentOwner).
     assert(Owner:FrontNameMeaning original ownerHandle owner)
      by(exact(declaration_name_frame names levels lists graph persistent scratch(heap s)original handles nameHandles levelHandles raw CurrentState State ownerHandle owner OwnerNow)).
     match type of Body with context[invoke ?program ?continuation "vi_order_in" ?args ?state]=>
      destruct(invoke program continuation "vi_order_in" args state)as[[innerValues inner]|error]eqn:InnerCall end;cbn[bind]in Body;[|discriminate].
     match type of InnerCall with invoke _ _ _ _ ?state=_=>
      destruct(inductive_order_in p names levels lists graph persistent scratch original output params budget nameBase ctorNames ctorBase records handles nameHandles levelHandles raw
       flatBase(List.concat listed)ownerHandle owner(typeAddress typeBase index)current(listedStart listed index)
       InnerLookup Check State Flat FlatOwned Owner Count FlatCount CountBound(listed_slice_bound listed index current CurrentListed)
       ltac:(intros ordinal name Found;exact(listed_name_at listed index current ordinal name CurrentListed Found))
       fuel state 0 prefix innerValues inner ltac:(lia)Protected Prefix ltac:(rewrite Nat.add_0_r;exact PrefixLength)
       ltac:(unfold orderInArgs;rewrite Nat.add_0_r;exact InnerCall))
       as[InnerLocals[InnerValues[InnerProtected[headRecords[headPointers[HeadSource[HeadPointers[InnerPrefix HeadLength]]]]]]]]
     end;subst innerValues.
     cbn[skipn]in HeadSource;rewrite Nat.sub_0_r in HeadLength.
     cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body;rewrite InnerLocals in Body;cbn[setLoc initial orderGoArgs heap locals localsInit nth Nat.eqb]in Body.
     rewrite successor_word in Body;rewrite <-(listed_next_start listed index current CurrentListed)in Body.
     match type of Body with context[invoke ?program ?continuation "vi_order_go" ?args ?state]=>
      destruct(invoke program continuation "vi_order_go" args state)as[[values after]|error]eqn:Recur end;cbn[bind]in Body;[|discriminate].
     match type of Recur with invoke _ _ _ _ ?state=_=>
      destruct(IH state(Datatypes.S index)(prefix++headPointers)values after ltac:(lia)InnerProtected InnerPrefix
       ltac:(rewrite length_app,PrefixLength,HeadLength;apply eq_sym;exact(listed_next_start listed index current CurrentListed))Recur)
       as[AfterLocals[Values[AfterProtected[tailRecords[tailPointers[TailSource[TailPointers[AfterPrefix TailLength]]]]]]]]
     end;subst values;cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body.
     injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[reflexivity|split;[exact Returned|split;[exact AfterProtected|]]].
     exists(headRecords++tailRecords),(headPointers++tailPointers);split.
     * rewrite(suffix_current _ owners index owner CurrentOwner),(suffix_current _ listed index current CurrentListed).
       cbn[ExportC.orderCtors];rewrite HeadSource;cbn[ExportC.bind];rewrite TailSource;reflexivity.
     * split;[apply Forall2_app;assumption|split].
       -- rewrite app_assoc;exact AfterPrefix.
       -- rewrite length_app,HeadLength,TailLength,(suffix_current _ listed index current CurrentListed);cbn[List.concat];rewrite length_app;reflexivity.
Qed.
End AguaLInductiveOrderGo.
Print Assumptions AguaLInductiveOrderGo.inductive_order_go.
