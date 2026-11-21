(** Original constructor-list reader derives the initial strict scan, the
    real ifl_ids invocation and both checked record-field writes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 ScanCursorResult ScanCursorNatList AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListResult AguaLFrontDeclMemberNatural
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdsCode
 AguaLFrontInductiveIdsNumber AguaLFrontInductiveIdsSource AguaLFrontInductiveNListCode
 AguaLFrontInductiveFieldPutCode AguaLFrontInductiveFieldPutExecution AguaLFrontInductiveNumExecution
 AguaLFrontInductiveNListIdsMemory.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 ScanCursorResult AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListResult AguaLFrontDeclMemberNatural
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveIdsCode
 AguaLFrontInductiveIdsNumber AguaLFrontInductiveIdsSource AguaLFrontInductiveNListCode
 AguaLFrontInductiveFieldPutCode AguaLFrontInductiveFieldPutExecution AguaLFrontInductiveNumExecution
 AguaLFrontInductiveNListIdsMemory.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveNListIdsExecution.
Local Opaque word byte U W eqb invoke exec bound add set64.
Theorem ind_nlist_ids_execution p fuel name s kind base start offset returned final ids ending:
 lookup p name=Some exactIndNList->
 lookup p "scan_nat_list"=Some(exactNatList "num_end")->
 lookup p "ifl_ids"=Some(exactIndIds "ifl_alloc" "num_end" "read_nat" "ifl_push")->
 IndIdsLookups p "num_end" "skip_digits" "read_nat" "ifl_push" "ifl_alloc"->
 lookup p "fld_put"=Some exactIndFieldPut->WorkReady(heap s)71->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U start))=Success ids ending->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name[kind;base;start;W 5;offset]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\
 exists populated vector count,heap final=indNListIdsMemory populated kind base offset vector count/\
 U vector=U(readWord(heap s)(tier0 71)(W 0))+1/\U count=Z.of_nat(List.length ids)/\
 WorkReady populated 71/\WorkSegment populated 71 vector(map(fun n=>W(Z.of_nat n))ids)/\
 WordStoreFrame[71]%nat(heap s)populated/\
 WorkPrefix(heap s)populated 71(readWord(heap s)(tier0 71)(W 0))/\Forall(fun n=>Z.of_nat n<wordModulus)ids/\
 bound(add base offset)(words populated(indFieldArray kind))=true/\
 bound(add base(add offset(W 1)))(words(indFieldMemory populated kind base offset vector)(indFieldArray kind))=true.
Proof.
 intros Lookup List Ids Callees Put Ready Size Read Run.
 unfold invoke at 1 in Run;rewrite Lookup in Run.
 cbn[exactIndNList body exec indNListBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run.
 match type of Run with
 |context[invoke ?program ?interpreter "scan_nat_list" ?args ?ready]=>
 destruct(invoke program interpreter "scan_nat_list"args ready)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
 destruct(nat_list_source_invoke p(Datatypes.S fuel)"scan_nat_list" "num_end" "skip_digits"ready start values after List
 (indIdsNumLookup _ _ _ _ _ _ Callees)(indIdsDigitsLookup _ _ _ _ _ _ Callees)Size Call)as[Values After];subst values after
 end.
 cbn[heap]in Run;rewrite Read in Run;cbn[encodeListWords sourceListWords]in Run.
 normalize_constants Run;normalize_constants Run;normalize_constants Run.
 match type of Run with
 |context[invoke ?program ?interpreter "ifl_ids" ?args ?ready]=>
 change interpreter with(exec p(Datatypes.S fuel))in Run;
 destruct(invoke p(exec p(Datatypes.S fuel))"ifl_ids"args ready)as[[values after]|error]eqn:IdsCall;cbn[bind]in Run;[|discriminate];
 destruct(ind_ids_source p(Datatypes.S fuel)"ifl_ids" "num_end" "skip_digits" "read_nat" "ifl_push" "ifl_alloc"
 ready start values after ids ending Ids Callees Ready Size Read IdsCall)
 as[AfterLocals[vector[count[Values[Base[Count[AfterReady[Segment[Frame[Prefix Ranges]]]]]]]]]];subst values
 end.
 normalize_constants Run;rewrite AfterLocals in Run;normalize_constants Run;normalize_constants Run.
 ind_field_write Run Put fuel.
 rewrite AfterLocals in Run;normalize_constants Run;normalize_constants Run.
 ind_field_write Run Put fuel.
 normalize_constants Run;normalize_constants Run.
 injection Run as Returned Final;subst returned final.
 split;[reflexivity|split;[reflexivity|]].
 exists(heap after),vector,count.
 split;[reflexivity|].
 split;[exact Base|].
 split;[exact Count|].
 split;[exact AfterReady|].
 split;[exact Segment|].
 split;[exact Frame|].
 split;[exact Prefix|].
 split;[exact Ranges|].
 split;assumption.
Qed.
End AguaLFrontInductiveNListIdsExecution.
Print Assumptions AguaLFrontInductiveNListIdsExecution.ind_nlist_ids_execution.
