(** The declaration payload loop carries either its initial absent pointer
    or a pointer justified by an actual strict source list parse. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLReadOnlyCalls AguaLFrontDeclMemberPayloadCode
 AguaLFrontDeclMemberList AguaLFrontDeclMemberShape AguaLFrontSourceConstantPayload
 AguaLFrontNatListCode AguaLFrontNumEndCode AguaLFrontSkipCode.
Import ListNotations X64Words AguaL AguaLReadOnlyCalls AguaLFrontDeclMemberPayloadCode
 AguaLFrontDeclMemberList AguaLFrontDeclMemberShape AguaLFrontSourceConstantPayload
 AguaLFrontNatListCode AguaLFrontNumEndCode AguaLFrontSkipCode.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclPointerState.
Definition DeclPointerState m pointer:=pointer=W 0\/exists ids,ListPointer m pointer ids.
Theorem decl_member_pointer_state calls p fuel s position key start n ps ty value hint height flags returned final:
 ReadOnlyClosed calls p->calls "d_member"=true->
 lookup p "d_member"=Some exactDeclMemberPayload->
 lookup p "scan_nat_list"=Some(exactNatList "num_end")->lookup p "num_end"=Some(exactNumEnd "skip_digits")->
 lookup p "skip_digits"=Some(exactSkip decimalClasses)->
 (Z.of_nat(List.length(bytes(heap s)243))<wordModulus)%Z->DeclPointerState(heap s)ps->
 invoke p(exec p fuel)"d_member"[position;key;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 hd(W 0)returned<>W 0->final=s /\DeclPointerState(heap final)(nth 2 returned(W 0)).
Proof.
 intros Closed Allowed Lookup List Number Digits Size Pointer Run Nonzero.
 pose proof(read_only_call calls p fuel "d_member"[position;key;start;n;ps;ty;value;hint;height;flags]s returned final Closed Allowed Run)as Final.
 split;[exact Final|];subst final;destruct fuel as[|fuel].
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - destruct(decl_member_shape p fuel "d_member"s position key start n ps ty value hint height flags returned s Lookup Run)
   as[Length[Old|[Key New]]].
   + rewrite Old;exact Pointer.
   + subst key;rewrite New;right.
     exact(decl_member_parameters_pointer p fuel "d_member"s position start n ps ty value hint height flags returned s
       Lookup List Number Digits Size Run Nonzero).
Qed.
End AguaLFrontDeclPointerState.
Print Assumptions AguaLFrontDeclPointerState.decl_member_pointer_state.
