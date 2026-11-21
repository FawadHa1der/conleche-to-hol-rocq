(** The actual declaration object iteration preserves parsed parameter-list
    provenance. Failed-progress and malformed-member exits return no pointer. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLReadOnlyCalls AguaLFrontDeclMemberPayloadCode
 AguaLFrontDeclObjectPayloadCode AguaLFrontDeclPointerState AguaLFrontNatListCode AguaLFrontNumEndCode AguaLFrontSkipCode.
Import ListNotations X64Words AguaL AguaLReadOnlyCalls AguaLFrontDeclMemberPayloadCode
 AguaLFrontDeclObjectPayloadCode AguaLFrontDeclPointerState AguaLFrontNatListCode AguaLFrontNumEndCode AguaLFrontSkipCode.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclObjectPointer.
Record DeclPayloadLookups(calls:string->bool)(p:program):Prop:={
 payload_closed:ReadOnlyClosed calls p;
 payload_next_allowed:calls "next_member"=true;
 payload_member_allowed:calls "d_member"=true;
 payload_member:lookup p "d_member"=Some exactDeclMemberPayload;
 payload_list:lookup p "scan_nat_list"=Some(exactNatList "num_end");
 payload_number:lookup p "num_end"=Some(exactNumEnd "skip_digits");
 payload_digits:lookup p "skip_digits"=Some(exactSkip decimalClasses)}.
Definition ObjectPointerResult signal m ls:=match signal with
 |Normal=>DeclPointerState m(ls 3%nat)
 |Returned values=>DeclPointerState m(nth 2 values(W 0))
 |Broke=>False end.
Local Opaque word byte U W eqb invoke exec.
Theorem decl_object_iteration_pointer calls p fuel s signal final:
 DeclPayloadLookups calls p->(Z.of_nat(List.length(bytes(heap s)243))<wordModulus)%Z->
 DeclPointerState(heap s)(locals s 3%nat)->
 step p(exec p fuel)declObjectPayloadIteration s=Ok(signal,final)->
 heap final=heap s /\ObjectPointerResult signal(heap final)(locals final).
Proof.
 intros[Closed NextAllowed MemberAllowed Member List Number Digits]Size Initial Run.
 unfold declObjectPayloadIteration in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)"next_member"[locals s 0%nat;locals s 1%nat]s)as[[mv ms]|error]eqn:Next;
 cbn[bind]in Run;[|discriminate].
 pose proof(read_only_call calls p fuel "next_member"[locals s 0%nat;locals s 1%nat]s mv ms Closed NextAllowed Next)as Same;subst ms.
 cbn[step evalC evalCmp evalE evalArgs bind setLocs setLoc heap locals Nat.eqb hd tl]in Run.
 destruct(eqb(hd(W 0)mv)(W 0))eqn:Bad;cbn[step evalC evalCmp evalE evalArgs bind setLocs setLoc heap locals Nat.eqb hd tl]in Run.
 - injection Run as Signal Final;subst signal final;split;[reflexivity|left;reflexivity].
 - destruct(eqb(hd(W 0)mv)(W 1))eqn:Close;cbn[step evalC evalCmp evalE evalArgs bind setLocs setLoc heap locals Nat.eqb hd tl]in Run.
   + injection Run as Signal Final;subst signal final;split;[reflexivity|exact Initial].
   + match type of Run with
     |context[invoke ?program ?interpreter "d_member" ?args ?ready]=>
       destruct(invoke program interpreter "d_member"args ready)as[[dv ds]|error]eqn:Child;cbn[bind]in Run;[|discriminate];
       pose proof(read_only_call calls program fuel "d_member"args ready dv ds Closed MemberAllowed Child)as Same;subst ds
     end.
     cbn[step evalC evalCmp evalE evalArgs bind setLocs setLoc heap locals Nat.eqb hd tl]in Run.
     destruct((U(hd(W 0)dv)<=?U(hd(W 0)(tl mv)))%Z)eqn:Progress;
       cbn[step evalC evalCmp evalE evalArgs bind setLocs setLoc heap locals Nat.eqb hd tl]in Run.
     * injection Run as Signal Final;subst signal final;split;[reflexivity|left;reflexivity].
     * assert(Nonzero:hd(W 0)dv<>W 0).
       { intro Zero;apply Z.leb_gt in Progress;rewrite Zero in Progress;change(U(W 0))with 0 in Progress;
         pose proof(U_range(hd(W 0)(tl mv)));lia. }
       match type of Child with
       |invoke ?program ?interpreter "d_member" [?position;?key;?start;?n;?ps;?ty;?value;?hint;?height;?flags] ?ready=Ok(_,_)=>
         pose proof(proj2(decl_member_pointer_state calls p fuel ready position key start n ps ty value hint height flags dv ready
          Closed MemberAllowed Member List Number Digits Size Initial Child Nonzero))as Pointer
       end.
       injection Run as Signal Final;subst signal final;split;[reflexivity|].
       cbn[ObjectPointerResult setLoc locals heap Nat.eqb].
       replace(hd(W 0)(tl(tl dv)))with(nth 2 dv(W 0))by(destruct dv as[|a[|b[|c rest]]];reflexivity).
       exact Pointer.
Qed.
End AguaLFrontDeclObjectPointer.
Print Assumptions AguaLFrontDeclObjectPointer.decl_object_iteration_pointer.
