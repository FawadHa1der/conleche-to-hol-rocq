(** Complete execution from the real scan_nat_list opening guard through
    initialization, its finite loop, and final exhaustion return. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode AguaLFrontNatListNumber AguaLFrontNatListLoopComplete.
Import ListNotations X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode AguaLFrontNatListNumber AguaLFrontNatListLoopComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatListEntryComplete.
Local Opaque word byte U W B UB add eqb.
Theorem nat_list_entry_complete p fuel numName digitsName s:
 lookup p numName=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 (List.length(bytes(heap s)243)+2<Datatypes.S fuel)%nat ->
 exists q t,step p(exec p fuel)(natListBodyEntry numName)s=Ok(q,t).
Proof.
 intros Number Digits Size Enough;unfold natListBodyEntry,natListGuard;cbn[step evalC evalE evalCmp bind].
 destruct(U(locals s 0%nat)<?U(len8(heap s)243))eqn:Inside;cbn[bind].
 - apply Z.ltb_lt in Inside;pose proof(len8_no_larger(heap s)243);pose proof(U_range(locals s 0%nat)).
   destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(locals s 0%nat))ltac:(lia))as[b Read].
   unfold ld8,mapResult,checked;rewrite Read;cbn[bind].
   destruct(eqb(W(UB b))(W 91));cbn[bind].
   + unfold natListIncrement;cbn[step evalE evalBin bind].
     set(start:=setLoc(setLoc s 0(add(locals s 0%nat)(W 1)))2(W 1)).
     destruct(nat_list_loop_complete p(Datatypes.S fuel)numName digitsName start Number Digits Size
      ltac:(cbn[start heap setLoc];lia))as[q[t Loop]].
     change(step p(exec p fuel)(natListLoop numName)start=Ok(q,t))in Loop.
     rewrite Loop;destruct q;cbn[bind];try rewrite nat_list_fail;eauto.
   + cbn[step bind];rewrite nat_list_fail;eauto.
 - cbn[step bind];rewrite nat_list_fail;eauto.
Qed.
End AguaLFrontNatListEntryComplete.
Print Assumptions AguaLFrontNatListEntryComplete.nat_list_entry_complete.
