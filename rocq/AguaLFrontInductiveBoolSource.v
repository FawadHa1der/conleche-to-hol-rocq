(** Actual Boolean field parsing derives the decoded payload, endpoint and
    exact conditional physical write from the original scanner call. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontBoolCode AguaLFrontMatchCode AguaLFrontSourceBool
 AguaLFrontInputList ScanCursorResult AguaLFrontDeclMemberNatural AguaLFrontInductiveBoolCode
 AguaLFrontInductiveFieldPutCode AguaLFrontInductiveFieldPutExecution.
Import ListNotations X64Words AguaL AguaLFrontBoolCode AguaLFrontMatchCode AguaLFrontSourceBool
 AguaLFrontInputList ScanCursorResult AguaLFrontDeclMemberNatural AguaLFrontInductiveBoolCode
 AguaLFrontInductiveFieldPutCode AguaLFrontInductiveFieldPutExecution.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveBoolSource.
Local Opaque word byte U W eqb invoke exec bound add set64.
Theorem ind_bool_source p fuel name s kind base start reader offset returned final flag ending:
 lookup p name=Some exactIndBool->
 lookup p "scan_bool"=Some(exactBool "match_lit")->lookup p "match_lit"=Some(exactMatch boolLiteralBytes)->
 lookup p "fld_put"=Some exactIndFieldPut->
 (Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus)%Z->
 ScanCursorResult.scanBool(frontInput(heap s))(Z.to_nat(U start))=Success flag ending->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name[kind;base;start;reader;offset]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\heap final=indBoolMemory(heap s)kind base reader offset flag.
Proof.
 intros Lookup Bool Match Put Size Read Run;unfold invoke at 1 in Run;rewrite Lookup in Run.
 cbn[exactIndBool body exec indBoolBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run.
 match type of Run with
 |context[invoke ?program ?interpreter "scan_bool" ?args ?ready]=>
 destruct(invoke program interpreter "scan_bool"args ready)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
 destruct(bool_source_invoke p(Datatypes.S fuel)"scan_bool" "match_lit"ready start values after Bool Match Size Call)as[Values After];
 subst values after
 end.
 cbn[heap]in Run;unfold boolSourceWords in Run;rewrite Read in Run.
 normalize_constants Run;normalize_constants Run;normalize_constants Run.
 unfold indBoolMemory;destruct(eqb reader(W 2))eqn:Store;normalize_constants Run.
 - match type of Run with
   |context[invoke ?program ?interpreter "fld_put"[?k;?b;?o;?v]?ready]=>
   change interpreter with(exec program(Datatypes.S fuel))in Run;
   rewrite(ind_field_put_invoke program fuel "fld_put"ready k b o v Put)in Run
   end.
   cbn[heap]in Run.
   match type of Run with context[if bound ?index ?array then _ else _]=>destruct(bound index array)eqn:Bound end;
   cbn[bind]in Run;[|discriminate].
   normalize_constants Run;normalize_constants Run;injection Run as Returned Final;subst;repeat split;reflexivity.
 - injection Run as Returned Final;subst;repeat split;reflexivity.
Qed.
End AguaLFrontInductiveBoolSource.
Print Assumptions AguaLFrontInductiveBoolSource.ind_bool_source.
