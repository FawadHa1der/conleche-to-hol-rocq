(** Complete original per-type constructor ordering: each actual vi_ctor call
    selects a source record, its pointer is written to the fresh output block,
    and recursion preserves the entire original input snapshot. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes Frontend ExportC X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLFrontIdGet AguaLWordStoreFrame
 AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLFrontDeclMeaningFrame AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveVectorOwnership
 AguaLFrontInductiveOrderCode AguaLFrontInductiveOrderSource AguaLFrontInductiveOrderMemory AguaLFrontInductiveOrderProtected AguaLFrontInductiveOrderInputs
 AguaLFrontInductiveOrderResult AguaLFrontInductiveOrderCtorContract AguaLFrontInductiveNestedSource AguaLInductiveTelescope.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted AguaLFrontIdGet AguaLWordStoreFrame
 AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLFrontDeclMeaningFrame AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveVectorOwnership
 AguaLFrontInductiveOrderCode AguaLFrontInductiveOrderSource AguaLFrontInductiveOrderMemory AguaLFrontInductiveOrderProtected AguaLFrontInductiveOrderInputs
 AguaLFrontInductiveOrderResult AguaLFrontInductiveOrderCtorContract AguaLFrontInductiveNestedSource AguaLInductiveTelescope.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLInductiveOrderIn.
Definition orderInArgs flatBase nameBase ctorBase count budget params output typeBase owner ordinal position:=
 [flatBase;nameBase;ctorBase;W(Z.of_nat count);budget;W(Z.of_nat params);output;typeBase;owner;W(Z.of_nat ordinal);W(Z.of_nat position)].
Local Opaque U W add mul eqb ld64 exec invoke.
Theorem inductive_order_in p names levels lists graph persistent scratch original output params budget nameBase ctorNames ctorBase records handles nameHandles levelHandles raw
 flatBase flat ownerHandle owner typeBase listed offset:
 lookup p "vi_order_in"=Some exactViOrderIn->
 OrderCtorCorrect p(ExportC.stateLk raw)params budget nameBase ctorNames ctorBase records original output->
 TenSourceState names levels lists graph persistent scratch original handles nameHandles levelHandles raw->
 NameVector original flatBase flat->VectorOwned original flatBase(List.length flat)->FrontNameMeaning original ownerHandle owner->
 readWord original(tier0 70)(add typeBase(W 4))=W(Z.of_nat(List.length listed))->
 List.length flat=List.length ctorNames->Z.of_nat(List.length ctorNames)<wordModulus->
 (offset+List.length listed<=List.length flat)%nat->
 (forall ordinal name,nth_error listed ordinal=Some name->nth_error flat(offset+ordinal)=Some name)->
 forall fuel s ordinal prefix returned final,
 (ordinal<=List.length listed)%nat->OrderProtected original(heap s)output(List.length ctorNames)->OrderPrefix(heap s)output prefix->
 List.length prefix=(offset+ordinal)%nat->
 invoke p(exec p fuel)"vi_order_in"(orderInArgs flatBase nameBase ctorBase(List.length ctorNames)budget params output typeBase ownerHandle ordinal(offset+ordinal))s=Ok(returned,final)->
 locals final=locals s/\returned=[W(Z.of_nat(offset+List.length listed))]/\OrderProtected original(heap final)output(List.length ctorNames)/\
 exists ordered pointers,ExportC.orderTypeCtors(ExportC.stateLk raw)params ctorNames records owner(skipn ordinal listed)ordinal=inr ordered/\
 Forall2(CtorPointer ctorBase records)pointers ordered/\OrderPrefix(heap final)output(prefix++pointers)/\List.length pointers=(List.length listed-ordinal)%nat.
Proof.
 intros Lookup Check State Flat FlatOwned Owner Count FlatCount CountBound SliceBound Slice fuel;induction fuel as[|fuel IH];
 intros s ordinal prefix returned final Ordinal Protected Prefix PrefixLength Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - assert(ListedBound:Z.of_nat(List.length listed)<wordModulus)by lia.
   assert(OrdinalBound:Z.of_nat ordinal<wordModulus)by lia.
   apply invoke_body with(fd:=exactViOrderIn)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   change(step p(exec p fuel)viOrderInBody(AguaL.State(heap s)(localsInit(orderInArgs flatBase nameBase ctorBase(List.length ctorNames)budget params output typeBase ownerHandle ordinal(offset+ordinal))))=Ok(signal,last))in Body.
   set(initial:=AguaL.State(heap s)(localsInit(orderInArgs flatBase nameBase ctorBase(List.length ctorNames)budget params output typeBase ownerHandle ordinal(offset+ordinal))))in *.
   unfold viOrderInBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial orderInArgs heap locals localsInit nth]in Body.
   destruct(ld64(heap s)(tier0 70)(add typeBase(W 4)))as[count|error]eqn:ReadCount;cbn[bind]in Body;[|discriminate].
   assert(Cell:readWord(heap s)(tier0 70)(add typeBase(W 4))=W(Z.of_nat(List.length listed))).
   { unfold readWord;rewrite(word_store_arrays _ _ _(order_original_frame _ _ _ _ Protected)(tier0 70))by(simpl;intuition discriminate);exact Count. }
   pose proof(front_id_ld64 _ _ _ _ ReadCount)as Size;rewrite Cell in Size;subst count.
   rewrite !U_W,!Z.mod_small in Body by lia.
   destruct(Z.leb(Z.of_nat(List.length listed))(Z.of_nat ordinal))eqn:Done;cbn[bind]in Body.
   + apply Z.leb_le in Done;assert(End:ordinal=List.length listed)by lia;subst ordinal.
     injection Body as Signal Last;subst signal last final;cbn[retVal initial orderInArgs heap locals localsInit nth]in Returned.
     split;[reflexivity|split;[exact Returned|split;[exact Protected|]]].
     exists[],[];rewrite skipn_all,app_nil_r,Nat.sub_diag;split;[reflexivity|split;[constructor|split;[exact Prefix|reflexivity]]].
   + apply Z.leb_gt in Done;destruct(nth_error listed ordinal)as[name|]eqn:Current;[|apply nth_error_None in Current;lia].
     assert(Position:(offset+ordinal<List.length ctorNames)%nat)by lia.
     assert(CurrentState:TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw)
      by(exact(order_input_state names levels lists graph persistent scratch original(heap s)output(List.length ctorNames)handles nameHandles levelHandles raw Protected State)).
     assert(CurrentFlat:NameVector(heap s)flatBase flat)
      by(exact(order_input_names names levels lists graph persistent scratch original(heap s)output(List.length ctorNames)handles nameHandles levelHandles raw flatBase flat Protected State FlatOwned Flat)).
     assert(CurrentOwner:FrontNameMeaning(heap s)ownerHandle owner)
      by(exact(declaration_name_frame names levels lists graph persistent scratch original(heap s)handles nameHandles levelHandles raw State CurrentState ownerHandle owner Owner)).
     cbn[initial orderInArgs heap locals localsInit nth]in Body.
     destruct(ld64(heap s)(tier0 71)(add flatBase(W(Z.of_nat(offset+ordinal)))))as[target|error]eqn:ReadTarget;cbn[bind]in Body;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ ReadTarget)as TargetWord.
     assert(Target:FrontNameMeaning(heap s)target name)by(rewrite <-TargetWord;apply CurrentFlat;apply Slice;exact Current).
     match type of Body with context[invoke ?program ?continuation "vi_ctor" ?args ?state]=>
      destruct(invoke program continuation "vi_ctor" args state)as[[checkedValues checked]|error]eqn:CtorCall end;cbn[bind]in Body;[|discriminate].
     destruct(Check fuel initial target name ordinal ownerHandle owner checkedValues checked Protected Target CurrentOwner OrdinalBound CtorCall)
      as[Checked[pointer[record[CheckedValues[Pointer Source]]]]];subst checked checkedValues.
     cbn[setLocs setLoc initial orderInArgs heap locals localsInit nth Nat.eqb hd tl]in Body.
     destruct(bound(add output(W(Z.of_nat(offset+ordinal))))(words(heap s)(tier0 71)))eqn:WriteBound;cbn[bind]in Body;[|discriminate].
     assert(WrittenProtected:OrderProtected original(set64(heap s)(tier0 71)(add output(W(Z.of_nat(offset+ordinal))))pointer)output(List.length ctorNames))
      by(exact(order_protected_write original(heap s)output(List.length ctorNames)(offset+ordinal)pointer Protected Position)).
     pose proof(order_prefix_append(heap s)output(List.length ctorNames)prefix pointer(order_output_owned _ _ _ _ Protected)Prefix ltac:(rewrite PrefixLength;exact Position))as WrittenPrefix.
     rewrite PrefixLength in WrittenPrefix.
     cbn[setHeap setLoc heap locals initial orderInArgs localsInit nth Nat.eqb]in Body;rewrite !successor_word in Body.
     rewrite <-Nat.add_succ_r in Body.
     match type of Body with context[invoke ?program ?continuation "vi_order_in" ?args ?state]=>
      destruct(invoke program continuation "vi_order_in" args state)as[[values after]|error]eqn:Recur end;cbn[bind]in Body;[|discriminate].
     match type of Recur with invoke _ _ _ _ ?state=_=>
      destruct(IH state(Datatypes.S ordinal)(prefix++[pointer])values after ltac:(lia)WrittenProtected WrittenPrefix
       ltac:(rewrite length_app;cbn[List.length];rewrite PrefixLength;lia)Recur)
       as[AfterLocals[Values[AfterProtected[ordered[pointers[Ordered[Pointers[AfterPrefix Length]]]]]]]]
     end;subst values;cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body.
     injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[reflexivity|split;[exact Returned|split;[exact AfterProtected|]]].
     exists(record::ordered),(pointer::pointers);split.
     * rewrite(suffix_current _ listed ordinal name Current);eapply order_type_cons;[exact Source|exact Ordered].
     * split;[constructor;assumption|split].
       -- rewrite <-app_assoc in AfterPrefix;cbn[app]in AfterPrefix;exact AfterPrefix.
       -- cbn[List.length];lia.
Qed.
End AguaLInductiveOrderIn.
Print Assumptions AguaLInductiveOrderIn.inductive_order_in.
