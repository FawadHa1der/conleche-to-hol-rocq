(** Actual next_member termination consumes at most one loop unfolding per
    remaining input byte, reserving two unfoldings for its deepest callee. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontKeyEndCode
 AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontMemberCode
 AguaLFrontMemberIteration AguaLFrontMemberTotal AguaLFrontMemberBodyComplete.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontKeyEndCode
 AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontMemberCode
 AguaLFrontMemberIteration AguaLFrontMemberTotal AguaLFrontMemberBodyComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMemberLoopComplete.
Local Opaque word byte U W B UB add sub eqb.
Theorem member_loop_complete p fuel keyName valueName skipName classifyName s:
 lookup p keyName=Some exactKeyEnd ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt ->groupsReady p frontKeyGroups ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 (List.length(bytes(heap s)243)-Z.to_nat(U(locals s 0%nat))+2<fuel)%nat ->
 exists q t,exec p fuel(memberLoop keyName valueName classifyName)s=Ok(q,t).
Proof.
 intros Key Value Skip Classify Ready;revert s;induction fuel as[|fuel IH];intros s Size Enough;[lia|].
 destruct fuel as[|[|fuel]];try lia.
 change(exists q t,step p(exec p(Datatypes.S(Datatypes.S fuel)))(memberLoop keyName valueName classifyName)s=Ok(q,t)).
 unfold memberLoop;cbn[step evalC evalE evalCmp bind].
 destruct(U(locals s 0%nat)<?U(len8(heap s)243))eqn:Inside;cbn[bind];[|eauto].
 destruct(member_body_complete p fuel keyName valueName skipName classifyName s
  Key Value Skip Classify Ready ltac:(apply Z.ltb_lt;exact Inside))as[r[u Body]].
 destruct(member_body_success p(Datatypes.S(Datatypes.S fuel))keyName valueName skipName classifyName s r u
  Key Value Skip Classify Ready Inside Body)as[Heap Post].
 rewrite Body;cbn[bind].
 destruct(memberNext(heap s)(locals s 0%nat)(locals s 1%nat))as[values|next want]eqn:Next.
 - cbn in Post;subst r;eauto.
 - destruct Post as[Normal[Index Want]];subst r.
   apply IH;[rewrite Heap;exact Size|].
   rewrite Heap,Index;destruct(member_more_progress(heap s)(locals s 0%nat)(locals s 1%nat)next want Size Next)
    as[Before Advance].
   rewrite Advance,Z2Nat.inj_add by(pose proof(U_range(locals s 0%nat));lia);cbn[Z.to_nat].
   pose proof(U_range(locals s 0%nat));lia.
Qed.
End AguaLFrontMemberLoopComplete.
Print Assumptions AguaLFrontMemberLoopComplete.member_loop_complete.
