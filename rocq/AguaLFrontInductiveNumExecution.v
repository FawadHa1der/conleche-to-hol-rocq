(** Original numeric-field execution derives both scanner calls, rejects
    the actual sentinel and performs the exact one- or two-field writes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSlotNatCode AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontSlotNatExecution AguaLFrontReadNatCode AguaLFrontReadNatExecution AguaLFrontReadNatValue
 AguaLFrontDeclMemberNatural AguaLFrontInductiveNumCode AguaLFrontInductiveFieldPutCode AguaLFrontInductiveFieldPutExecution.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSlotNatCode AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontSlotNatExecution AguaLFrontReadNatCode AguaLFrontReadNatExecution AguaLFrontReadNatValue
 AguaLFrontDeclMemberNatural AguaLFrontInductiveNumCode AguaLFrontInductiveFieldPutCode AguaLFrontInductiveFieldPutExecution.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveNumExecution.
Local Opaque word byte U W eqb invoke exec bound add set64 slotNatValue readNatValue.
Ltac ind_field_write Run Put fuel:=
 match type of Run with
 |context[invoke ?program ?interpreter "fld_put"[?k;?b;?o;?v]?ready]=>
 change interpreter with(exec program(Datatypes.S fuel))in Run;
 rewrite(ind_field_put_invoke program fuel "fld_put"ready k b o v Put)in Run
 end;
 cbn[heap]in Run;
 match type of Run with context[if bound ?index ?array then _ else _]=>destruct(bound index array)eqn:? end;
 cbn[bind]in Run;[|discriminate];normalize_constants Run;normalize_constants Run.
Theorem ind_num_execution p fuel name s kind base position start reader offset returned final:
 lookup p name=Some exactIndNum->
 lookup p "slot_nat"=Some(exactSlotNat "num_end")->lookup p "num_end"=Some(exactNumEnd "skip_digits")->
 lookup p "skip_digits"=Some(exactSkip decimalClasses)->lookup p "read_nat"=Some exactReadNat->
 lookup p "fld_put"=Some exactIndFieldPut->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name[kind;base;position;start;reader;offset]s=Ok(returned,final)->
 returned=[slotNatValue(heap s)position start]/\locals final=locals s/\
 readNatValue(heap s)start(slotNatValue(heap s)position start)<>W 18446744073709551615/\
 heap final=indNumMemory(heap s)kind base reader offset(readNatValue(heap s)start(slotNatValue(heap s)position start)).
Proof.
 intros Lookup Slot Number Digits Read Put Run;unfold invoke at 1 in Run;rewrite Lookup in Run.
 cbn[exactIndNum body exec indNumBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run.
 match type of Run with
 |context[invoke ?program ?interpreter "slot_nat" ?args ?ready]=>
 destruct(invoke program interpreter "slot_nat"args ready)as[[sv ss]|error]eqn:SlotCall;cbn[bind]in Run;[|discriminate];
 destruct(slot_nat_invoke program(Datatypes.S fuel)"slot_nat" "num_end" "skip_digits"ready position start sv ss Slot Number Digits SlotCall)
 as[SV SS];subst sv ss
 end.
 normalize_constants Run.
 match type of Run with
 |context[invoke ?program ?interpreter "read_nat"[?index;?ending]?ready]=>
 destruct(invoke program interpreter "read_nat"[index;ending]ready)as[[rv rs]|error]eqn:ReadCall;cbn[bind]in Run;[|discriminate];
 destruct(read_nat_invoke program(Datatypes.S fuel)"read_nat"ready index ending rv rs Read ReadCall)
 as[numeric[Model[RV RS]]];subst rv rs;apply read_nat_model_value in Model;subst numeric
 end.
 normalize_constants Run;normalize_constants Run.
 destruct(eqb(readNatValue(heap s)start(slotNatValue(heap s)position start))(W 18446744073709551615))eqn:Sentinel;
 normalize_constants Run;[discriminate|].
 apply eqb_false in Sentinel;unfold indNumMemory,indNumPrefix,indNumOffset.
 destruct(eqb reader(W 6))eqn:Optional;normalize_constants Run.
 - ind_field_write Run Put fuel;ind_field_write Run Put fuel.
   injection Run as Returned Final;subst;repeat split;try reflexivity;exact Sentinel.
 - ind_field_write Run Put fuel.
   injection Run as Returned Final;subst;repeat split;try reflexivity;exact Sentinel.
Qed.
End AguaLFrontInductiveNumExecution.
Print Assumptions AguaLFrontInductiveNumExecution.ind_num_execution.
