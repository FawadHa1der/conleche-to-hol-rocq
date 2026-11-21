(** Actual unsafe-flag extraction agrees with the strict source Boolean
    parser, keeping false distinct from parse failure. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclMemberPayloadCode AguaLFrontDeclMemberNatural
 AguaLFrontBoolCode AguaLFrontMatchCode AguaLFrontSourceBool AguaLFrontInputList ScanCursorResult.
Import ListNotations X64Words AguaL AguaLFrontDeclMemberPayloadCode AguaLFrontDeclMemberNatural
 AguaLFrontBoolCode AguaLFrontMatchCode AguaLFrontSourceBool AguaLFrontInputList ScanCursorResult.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclMemberBool.
Definition declBoolResult m start n ps ty value hint height:=
 match ScanCursorResult.scanBool(frontInput m)(Z.to_nat(U start))with
 |Success flag ending=>[W(Z.of_nat ending);n;ps;ty;value;hint;height;if flag then W 1 else W 0]
 |Failure _ _=>[W 0;n;ps;ty;value;hint;height;W 0]end.
Local Opaque word byte U W eqb invoke exec.
Theorem decl_member_bool p fuel name s position start n ps ty value hint height flags returned final:
 lookup p name=Some exactDeclMemberPayload->
 lookup p "scan_bool"=Some(exactBool "match_lit")->lookup p "match_lit"=Some(exactMatch boolLiteralBytes)->
 (Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus)%Z->
 invoke p(exec p(Datatypes.S fuel))name[position;W 26;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 final=s /\returned=declBoolResult(heap s)start n ps ty value hint height.
Proof.
 intros Lookup Bool Match Size Run;unfold invoke at 1 in Run;rewrite Lookup in Run.
 cbn[exactDeclMemberPayload body exec declMemberPayloadBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run.
 normalize_constants Run;normalize_constants Run;normalize_constants Run.
 match type of Run with
 |context[invoke ?program ?interpreter "scan_bool" ?args ?ready]=>
 destruct(invoke program interpreter "scan_bool"args ready)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
 destruct(bool_source_invoke p fuel "scan_bool" "match_lit"ready start values after Bool Match Size Call)as[Values After];
 subst values after
 end.
 cbn[heap]in Run;unfold boolSourceWords in Run;unfold declBoolResult.
 destruct(ScanCursorResult.scanBool(frontInput(heap s))(Z.to_nat(U start)))as[flag ending|tag index]eqn:Read.
 all:normalize_constants Run;normalize_constants Run;normalize_constants Run.
 all:destruct s;injection Run as Returned Final;subst;split;reflexivity.
Qed.
End AguaLFrontDeclMemberBool.
Print Assumptions AguaLFrontDeclMemberBool.decl_member_bool.
