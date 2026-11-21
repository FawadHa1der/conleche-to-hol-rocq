(** The original object-list entry derives its size/allocation calls and
    complete finite loop history, including the actual three-word result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
 AguaLFrontInductiveObjectListCode AguaLFrontInductiveObjectListTrace AguaLFrontInductiveObjectListCount.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
 AguaLFrontInductiveObjectListCode AguaLFrontInductiveObjectListTrace AguaLFrontInductiveObjectListCount.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveObjectListEntry.
Local Opaque U W add indObjectListLoop.
Theorem ind_object_list_body p fuel s signal final:
 step p(exec p fuel)indObjectListBody s=Ok(signal,final)->
 U(locals s 0)<U(len8(heap s)243)/\exists b sizeValues sized allocationValues allocated count total ending,
 getZ(bytes(heap s)243)(U(locals s 0))=Some b/\W(UB b)=W 91/\
 invoke p(exec p fuel)"ind_size"[locals s 1]s=Ok(sizeValues,sized)/\
 invoke p(exec p fuel)"fld_alloc"[locals s 1;W 0](setLoc sized 8(hd(W 0)sizeValues))=Ok(allocationValues,allocated)/\
 IndObjectListTrace p(setLoc(setLoc allocated 3(hd(W 0)allocationValues))2(add(locals s 0)(W 1)))count signal final/\
 signal=Returned[hd(W 0)allocationValues;total;ending]/\total=indObjectCountAfter count(locals s 4).
Proof.
 intro Run;cbn[indObjectListBody step evalC evalE evalCmp bind]in Run.
 destruct(U(len8(heap s)243)<=?U(locals s 0))eqn:End;cbn[bind]in Run;[discriminate|].
 apply Z.leb_gt in End;unfold ld8 in Run.
 destruct(getZ(bytes(heap s)243)(U(locals s 0)))as[b|]eqn:Byte;cbn[mapResult checked bind]in Run;[|discriminate].
 destruct(eqb(W(UB b))(W 91))eqn:Open;cbn[negb bind]in Run;[|discriminate].
 cbn[step evalE evalArgs bind]in Run.
 destruct(invoke p(exec p fuel)"ind_size"[locals s 1]s)as[[sizeValues sized]|error]eqn:Size;
 cbn[bind]in Run;[|discriminate].
 pose proof(@invoke_locals p(exec p fuel)"ind_size"[locals s 1]s sizeValues sized Size)as SizedLocals.
 cbn[setLocs hd tl step evalE evalArgs bind locals setLoc Nat.eqb]in Run;rewrite SizedLocals in Run.
 destruct(invoke p(exec p fuel)"fld_alloc"[locals s 1;W 0](setLoc sized 8(hd(W 0)sizeValues)))
 as[[allocationValues allocated]|error]eqn:Allocate;cbn[bind]in Run;[|discriminate].
 pose proof(@invoke_locals p(exec p fuel)"fld_alloc"[locals s 1;W 0](setLoc sized 8(hd(W 0)sizeValues))
 allocationValues allocated Allocate)as AllocatedLocals.
 cbn[setLocs hd tl step evalE evalArgs evalBin bind locals setLoc Nat.eqb]in Run.
 rewrite AllocatedLocals in Run;cbn[locals setLoc Nat.eqb]in Run;rewrite SizedLocals in Run.
 set(ready:=setLoc(setLoc allocated 3(hd(W 0)allocationValues))2(add(locals s 0)(W 1)))in *.
 destruct(step p(exec p fuel)indObjectListLoop ready)as[[r middle]|error]eqn:Loop;cbn[bind]in Run;[|discriminate].
 change(exec p(Datatypes.S fuel)indObjectListLoop ready=Ok(r,middle))in Loop.
 destruct(ind_object_list_trace p(Datatypes.S fuel)ready r middle Loop)as[count Trace].
 destruct(ind_object_trace_return p ready count r middle Trace)as[total[ending[Returned Count]]].
 cbn[ready locals setLoc Nat.eqb]in Returned,Count;rewrite AllocatedLocals in Count;
 cbn[locals setLoc Nat.eqb]in Count;rewrite SizedLocals in Count.
 subst r;cbn[bind]in Run;injection Run as Signal Final;subst signal final.
 split;[exact End|exists b,sizeValues,sized,allocationValues,allocated,count,total,ending].
 split;[reflexivity|split;[apply eqb_spec;exact Open|split;[reflexivity|split;[exact Allocate|]]]].
 split;[exact Trace|split;[reflexivity|exact Count]].
Qed.
Theorem ind_object_list_result p fuel name s start kind returned final:
 lookup p name=Some exactIndObjectList->
 invoke p(exec p fuel)name[start;kind]s=Ok(returned,final)->
 locals final=locals s/\exists base count ending objects,
 returned=[base;count;ending]/\count=indObjectCountAfter objects(W 0)/\
 U count=Z.of_nat objects/\Z.of_nat objects<wordModulus.
Proof.
 intros Code Run;apply invoke_body with(fd:=exactIndObjectList)in Run;[|exact Code].
 destruct Run as[signal[last[Body[Returned Final]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)indObjectListBody(State(heap s)(localsInit[start;kind]))=Ok(signal,last))in Body.
 destruct(ind_object_list_body p fuel(State(heap s)(localsInit[start;kind]))signal last Body)
 as[Bound[b[sizeValues[sized[allocationValues[allocated[objects[count[ending[Byte[Open[Size[Allocate[Trace[Signal Count]]]]]]]]]]]]]]].
 match type of Trace with IndObjectListTrace ?program ?ready ?n ?sig ?last=>
 pose proof(ind_object_trace_count_bound program ready n sig last Trace)as Limit;
 pose proof(U_range(locals ready 2))as CursorRange end.
 assert(SizeBound:Z.of_nat objects<wordModulus)by lia.
 change(count=indObjectCountAfter objects(W 0))in Count.
 subst signal final;cbn[retVal]in Returned;split;[reflexivity|exists(hd(W 0)allocationValues),count,ending,objects].
 split;[exact Returned|split;[exact Count|split;[|exact SizeBound]]].
 rewrite Count,ind_object_count_after;change(U(W 0))with 0;rewrite Z.add_0_l,Z.mod_small;lia.
Qed.
End AguaLFrontInductiveObjectListEntry.
Print Assumptions AguaLFrontInductiveObjectListEntry.ind_object_list_body.
Print Assumptions AguaLFrontInductiveObjectListEntry.ind_object_list_result.
