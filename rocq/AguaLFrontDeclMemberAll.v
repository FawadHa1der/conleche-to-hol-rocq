(** The original all field validates its list but preserves every semantic
    declaration payload slot, as the source parser's slotDrop does. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclMemberPayloadCode AguaLFrontDeclMemberNatural
 AguaLFrontNatListCode AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListResult AguaLFrontNatListTotal
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListResult AguaLFrontInputList ScanCursorResult ScanCursorNatList.
Import ListNotations X64Words AguaL AguaLFrontDeclMemberPayloadCode AguaLFrontDeclMemberNatural
 AguaLFrontNatListCode AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListResult AguaLFrontNatListTotal
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListResult AguaLFrontInputList ScanCursorResult.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclMemberAll.
Local Opaque word byte U W eqb invoke exec.
Theorem decl_member_all p fuel name s position start n ps ty value hint height flags returned final:
 lookup p name=Some exactDeclMemberPayload->
 lookup p "scan_nat_list"=Some(exactNatList "num_end")->lookup p "num_end"=Some(exactNumEnd "skip_digits")->
 lookup p "skip_digits"=Some(exactSkip decimalClasses)->
 (Z.of_nat(List.length(bytes(heap s)243))<wordModulus)%Z->
 invoke p(exec p(Datatypes.S fuel))name[position;W 1;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 final=s/\returned=[hd(W 0)(natListValue(heap s)start);n;ps;ty;value;hint;height;flags].
Proof.
 intros Lookup List Number Digits Size Run;unfold invoke at 1 in Run;rewrite Lookup in Run.
 cbn[exactDeclMemberPayload body exec declMemberPayloadBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run.
 repeat progress(normalize_constants Run).
 match type of Run with
 |context[invoke ?program ?interpreter "scan_nat_list" ?args ?ready]=>
 destruct(invoke program interpreter "scan_nat_list"args ready)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
 destruct(nat_list_result p fuel "scan_nat_list" "num_end" "skip_digits"ready start values after List Number Digits Size Call)
 as[Values After];subst values after
 end.
 repeat progress(normalize_constants Run).
 destruct s;injection Run as Returned Final;subst;split;reflexivity.
Qed.
Theorem decl_member_all_source p fuel name s position start n ps ty value hint height flags returned final ids ending:
 lookup p name=Some exactDeclMemberPayload->
 lookup p "scan_nat_list"=Some(exactNatList "num_end")->lookup p "num_end"=Some(exactNumEnd "skip_digits")->
 lookup p "skip_digits"=Some(exactSkip decimalClasses)->
 (Z.of_nat(List.length(bytes(heap s)243))<wordModulus)%Z->
 ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U start))=Success ids ending->
 invoke p(exec p(Datatypes.S fuel))name[position;W 1;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 final=s/\returned=[W(Z.of_nat ending);n;ps;ty;value;hint;height;flags].
Proof.
 intros Lookup List Number Digits Size Read Run.
 destruct(decl_member_all p fuel name s position start n ps ty value hint height flags returned final
 Lookup List Number Digits Size Run)as[Final Returned].
 rewrite nat_list_source,Read in Returned by exact Size;cbn[encodeListWords sourceListWords map hd]in Returned.
 split;assumption.
Qed.
End AguaLFrontDeclMemberAll.
Print Assumptions AguaLFrontDeclMemberAll.decl_member_all.
