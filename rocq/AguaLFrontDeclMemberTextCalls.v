(** The original hint/safety/quotient member derives its endpoint from the
    real scanner call; later metadata extraction preserves that endpoint. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLReadOnlyCalls AguaLInvokeResults
 AguaLFrontDeclMemberPayloadCode AguaLFrontDeclMemberNatural.
Import ListNotations X64Words AguaL AguaLReadOnlyCalls AguaLInvokeResults
 AguaLFrontDeclMemberPayloadCode AguaLFrontDeclMemberNatural.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclMemberTextCalls.
Inductive DeclTextField:=TextHint|TextSafety|TextQuotient.
Definition declTextKey field:=match field with TextHint=>W 15|TextSafety=>W 54|TextQuotient=>W 28 end.
Definition declTextScanner field:=match field with TextHint=>"scan_hints"|_=>"scan_string"end.
Definition declTextValue field:=match field with TextHint=>"hints_val"|_=>"str_code"end.
Local Opaque word byte U W eqb invoke exec.
Theorem decl_member_text_calls calls p fuel name field s position start n ps ty value hint height flags returned final:
 ReadOnlyClosed calls p->calls(declTextScanner field)=true->calls(declTextValue field)=true->
 lookup p name=Some exactDeclMemberPayload->
 invoke p(exec p(Datatypes.S fuel))name[position;declTextKey field;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 final=s /\exists scanned,invoke p(exec p fuel)(declTextScanner field)[start]s=Ok(scanned,s)/\
 hd(W 0)returned=hd(W 0)scanned.
Proof.
 intros Closed ScanAllowed ValueAllowed Lookup Run;destruct field;
 cbn[declTextKey declTextScanner declTextValue]in *.
 all:unfold invoke at 1 in Run;rewrite Lookup in Run;
 cbn[exactDeclMemberPayload body exec declMemberPayloadBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run;
 repeat progress(normalize_constants Run).
 all:multimatch type of Run with
 |context[invoke ?program(exec ?program ?remaining) ?scanner [?index] ?ready]=>
  destruct(invoke program(exec program remaining)scanner[index]ready)as[[scanned after]|error]eqn:Scan;cbn[bind]in Run;[|discriminate];
  pose proof(read_only_call calls program remaining scanner[index]ready scanned after Closed ScanAllowed Scan)as Same;subst after;
  pose proof(invoke_read_only_reframe program(exec program remaining)scanner[index]s(locals ready)scanned Scan)as Caller
 end.
 all:repeat progress(normalize_constants Run).
 all:multimatch type of Run with
 |context[invoke ?program(exec ?program ?remaining) ?extractor ?args ?ready]=>
  destruct(invoke program(exec program remaining)extractor args ready)as[[metadata after]|error]eqn:Metadata;cbn[bind]in Run;[|discriminate];
  pose proof(read_only_call calls program remaining extractor args ready metadata after Closed ValueAllowed Metadata)as Same;subst after
 end.
 all:repeat progress(normalize_constants Run).
 all:destruct s;injection Run as Returned Final;subst returned final;split;[reflexivity|exists scanned;split;[exact Caller|reflexivity]].
Qed.
End AguaLFrontDeclMemberTextCalls.
Print Assumptions AguaLFrontDeclMemberTextCalls.decl_member_text_calls.
