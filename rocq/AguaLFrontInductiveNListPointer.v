(** Actual levelParams and all-list branches derive exact source endpoints
    and retained source-list pointers. The constructor-vector branch is
    deliberately excluded until its separate allocator/loop proof. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList ScanCursorResult ScanCursorNatList
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode AguaLFrontSourceNatListModel AguaLFrontSourceNatListResult
 AguaLFrontSourceConstantPayload AguaLFrontDeclMemberNatural AguaLFrontInductiveNListCode
 AguaLFrontInductiveFieldPutCode AguaLFrontInductiveFieldPutExecution AguaLFrontInductiveNumExecution.
Import ListNotations X64Words AguaL AguaLFrontInputList ScanCursorResult
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode AguaLFrontSourceNatListModel AguaLFrontSourceNatListResult
 AguaLFrontSourceConstantPayload AguaLFrontDeclMemberNatural AguaLFrontInductiveNListCode
 AguaLFrontInductiveFieldPutCode AguaLFrontInductiveFieldPutExecution AguaLFrontInductiveNumExecution.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveNListPointer.
Local Opaque word byte U W eqb invoke exec bound add set64.
Theorem ind_nlist_pointer p fuel name s kind base start offset returned final(keep:bool)ids ending:
 lookup p name=Some exactIndNList->
 lookup p "scan_nat_list"=Some(exactNatList "num_end")->lookup p "num_end"=Some(exactNumEnd "skip_digits")->
 lookup p "skip_digits"=Some(exactSkip decimalClasses)->lookup p "fld_put"=Some exactIndFieldPut->
 (Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus)%Z->
 ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U start))=Success ids ending->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name[kind;base;start;if keep then W 3 else W 4;offset]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\
 heap final=indNListPointerMemory(heap s)kind base offset keep start/\ListPointer(heap final)start ids.
Proof.
 intros Lookup List Number Digits Put Size Read Run;destruct keep.
 all:unfold invoke at 1 in Run;rewrite Lookup in Run;
 cbn[exactIndNList body exec indNListBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run.
 all:match type of Run with
 |context[invoke ?program ?interpreter "scan_nat_list" ?args ?ready]=>
 destruct(invoke program interpreter "scan_nat_list"args ready)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
 destruct(nat_list_source_invoke p(Datatypes.S fuel)"scan_nat_list" "num_end" "skip_digits" ready start values after List Number Digits Size Call)as[Values After];
 subst values after
 end.
 all:cbn[heap]in Run;rewrite Read in Run;cbn[encodeListWords sourceListWords]in Run;
 normalize_constants Run;normalize_constants Run;normalize_constants Run.
 - ind_field_write Run Put fuel.
   injection Run as Returned Final;subst;split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
   exists ending;exact Read.
 - injection Run as Returned Final;subst;split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
   exists ending;exact Read.
Qed.
End AguaLFrontInductiveNListPointer.
Print Assumptions AguaLFrontInductiveNListPointer.ind_nlist_pointer.
