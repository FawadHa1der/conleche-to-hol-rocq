(** The original declaration payload member stores the actual parsed list
    pointer. Its successful nonzero endpoint derives a strict ListPointer. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclMemberPayloadCode AguaLFrontNatListCode
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListResult AguaLFrontNatListTotal
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListResult AguaLFrontInputList AguaLFrontSourceConstantPayload
 ScanCursorResult ScanCursorNatList.
Import ListNotations X64Words AguaL AguaLFrontDeclMemberPayloadCode AguaLFrontNatListCode
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListResult AguaLFrontNatListTotal
 AguaLFrontSourceNatListModel AguaLFrontSourceNatListResult AguaLFrontInputList AguaLFrontSourceConstantPayload.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclMemberList.
Local Opaque word byte U W eqb invoke exec.
Theorem decl_member_parameters p fuel name s position start n ps ty value hint height flags returned final:
 lookup p name=Some exactDeclMemberPayload->
 lookup p "scan_nat_list"=Some(exactNatList "num_end")->lookup p "num_end"=Some(exactNumEnd "skip_digits")->
 lookup p "skip_digits"=Some(exactSkip decimalClasses)->
 (Z.of_nat(List.length(bytes(heap s)243))<wordModulus)%Z->
 invoke p(exec p(Datatypes.S fuel))name[position;W 31;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 final=s /\returned=[hd(W 0)(natListValue(heap s)start);n;start;ty;value;hint;height;flags].
Proof.
 intros Lookup List Number Digits Size Run;unfold invoke at 1 in Run;rewrite Lookup in Run.
 cbn[exactDeclMemberPayload body exec declMemberPayloadBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run.
 change(eqb(W 31)(W 34))with false in Run;change(eqb(W 31)(W 61))with false in Run;
 change(eqb(W 31)(W 65))with false in Run;change(eqb(W 31)(W 31))with true in Run;
 cbn[bind step evalArgs evalE locals localsInit nth]in Run.
 destruct(invoke p(exec p fuel)"scan_nat_list"[start](State(heap s)(localsInit[position;W 31;start;n;ps;ty;value;hint;height;flags])))
 as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
 destruct(nat_list_result p fuel "scan_nat_list" "num_end" "skip_digits"
 (State(heap s)(localsInit[position;W 31;start;n;ps;ty;value;hint;height;flags]))start values after List Number Digits Size Call)
 as[Values After];subst values after.
 cbn[step evalC evalCmp evalE evalArgs bind setLocs setLoc heap locals localsInit nth Nat.eqb hd tl]in Run.
 change(eqb(W 31)(W 31))with true in Run;cbn[bind step evalArgs evalE retVal locals setLoc Nat.eqb hd tl]in Run.
 destruct s;injection Run as Returned Final;subst;split;reflexivity.
Qed.
Theorem decl_member_parameters_pointer p fuel name s position start n ps ty value hint height flags returned final:
 lookup p name=Some exactDeclMemberPayload->
 lookup p "scan_nat_list"=Some(exactNatList "num_end")->lookup p "num_end"=Some(exactNumEnd "skip_digits")->
 lookup p "skip_digits"=Some(exactSkip decimalClasses)->
 (Z.of_nat(List.length(bytes(heap s)243))<wordModulus)%Z->
 invoke p(exec p(Datatypes.S fuel))name[position;W 31;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 hd(W 0)returned<>W 0->exists ids,ListPointer(heap final)start ids.
Proof.
 intros Lookup List Number Digits Size Run Nonzero.
 destruct(decl_member_parameters p fuel name s position start n ps ty value hint height flags returned final Lookup List Number Digits Size Run)
 as[Final Returned];subst final returned;cbn[hd]in Nonzero.
 rewrite nat_list_source in Nonzero by exact Size.
 destruct(ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U start)))as[ids ending|tag index]eqn:Read.
 - exists ids,ending;exact Read.
 - cbn[sourceListWords encodeListWords map hd]in Nonzero;contradiction.
Qed.
End AguaLFrontDeclMemberList.
Print Assumptions AguaLFrontDeclMemberList.decl_member_parameters_pointer.
