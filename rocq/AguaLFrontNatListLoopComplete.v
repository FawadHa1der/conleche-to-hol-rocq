(** Complete execution of the real natural-list loop. Numeric transitions
    advance by their actual num_end result; other continuations consume a byte. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode
 AguaLFrontNatListNumber AguaLFrontNatListIteration AguaLFrontNatListTotal AguaLFrontNatListBodyComplete.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode
 AguaLFrontNatListNumber AguaLFrontNatListIteration AguaLFrontNatListTotal AguaLFrontNatListBodyComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatListLoopComplete.
Local Opaque word byte U W B UB add eqb.
Theorem nat_list_loop_complete p fuel numName digitsName s:
 lookup p numName=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 (List.length(bytes(heap s)243)-Z.to_nat(U(locals s 0%nat))+2<fuel)%nat ->
 exists q t,exec p fuel(natListLoop numName)s=Ok(q,t).
Proof.
 intros Number Digits;revert s;induction fuel as[|fuel IH];intros s Size Enough;[lia|].
 destruct fuel as[|[|fuel]];try lia.
 change(exists q t,step p(exec p(Datatypes.S(Datatypes.S fuel)))(natListLoop numName)s=Ok(q,t)).
 unfold natListLoop;cbn[step evalC evalE evalCmp bind].
 destruct(U(locals s 0%nat)<?U(len8(heap s)243))eqn:Inside;cbn[bind];[|eauto].
 destruct(nat_list_body_complete p fuel numName digitsName s Number Digits ltac:(apply Z.ltb_lt;exact Inside))as[r[u Body]].
 destruct(nat_list_body p(Datatypes.S(Datatypes.S fuel))numName digitsName s r u Number Digits Inside Body)as[Heap Post].
 rewrite Body;cbn[bind].
 destruct(natListNext(heap s)(locals s 0%nat)(locals s 1%nat)(locals s 2%nat))as[values|next count want]eqn:Next.
 - cbn in Post;subst r;eauto.
 - destruct Post as[Normal[Index[Count Want]]];subst r.
   apply IH;[rewrite Heap;exact Size|].
   rewrite Heap,Index;destruct(nat_list_more_progress(heap s)(locals s 0%nat)(locals s 1%nat)(locals s 2%nat)
    next count want Size Next)as[Progress Bound].
   pose proof(U_range(locals s 0%nat));pose proof(U_range next);lia.
Qed.
End AguaLFrontNatListLoopComplete.
Print Assumptions AguaLFrontNatListLoopComplete.nat_list_loop_complete.
