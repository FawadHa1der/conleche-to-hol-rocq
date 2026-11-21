(** Exact source list payload for levelParams, including the endpoint and
    the pointer retained by the second declaration parsing pass. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclMemberPayloadCode AguaLFrontDeclMemberList
 AguaLFrontNatListCode AguaLFrontNumEndCode AguaLFrontSkipCode AguaLFrontSourceNatListModel
 AguaLFrontSourceNatListResult AguaLFrontSourceConstantPayload AguaLFrontInputList ScanCursorResult ScanCursorNatList.
Import ListNotations X64Words AguaL AguaLFrontDeclMemberPayloadCode AguaLFrontDeclMemberList
 AguaLFrontNatListCode AguaLFrontNumEndCode AguaLFrontSkipCode AguaLFrontSourceNatListModel
 AguaLFrontSourceNatListResult AguaLFrontSourceConstantPayload AguaLFrontInputList ScanCursorResult.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclMemberListSource.
Theorem decl_member_parameter_source p fuel name s position start n ps ty value hint height flags returned final ids ending:
 lookup p name=Some exactDeclMemberPayload->
 lookup p "scan_nat_list"=Some(exactNatList "num_end")->lookup p "num_end"=Some(exactNumEnd "skip_digits")->
 lookup p "skip_digits"=Some(exactSkip decimalClasses)->
 (Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus)%Z->
 ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U start))=Success ids ending->
 invoke p(exec p(Datatypes.S fuel))name[position;W 31;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 final=s/\returned=[W(Z.of_nat ending);n;start;ty;value;hint;height;flags]/\ListPointer(heap final)start ids.
Proof.
 intros Lookup List Number Digits Size Read Run.
 destruct(decl_member_parameters p fuel name s position start n ps ty value hint height flags returned final
 Lookup List Number Digits Size Run)as[Final Returned].
 rewrite nat_list_source,Read in Returned by exact Size;cbn[encodeListWords sourceListWords map hd]in Returned.
 subst final returned;split;[reflexivity|split;[reflexivity|exists ending;exact Read]].
Qed.
End AguaLFrontDeclMemberListSource.
Print Assumptions AguaLFrontDeclMemberListSource.decl_member_parameter_source.
