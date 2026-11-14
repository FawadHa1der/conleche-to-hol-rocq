(** Every reached member-loop body executes: its initial byte is guarded,
    and the quote branch has a constructed complete callee chain. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontSkipCode AguaLFrontKeyEndCode AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups
 AguaLFrontMemberCode AguaLFrontMemberQuote AguaLFrontMemberIteration AguaLFrontMemberQuoteComplete.
Import ListNotations X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontSkipCode AguaLFrontKeyEndCode AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups
 AguaLFrontMemberCode AguaLFrontMemberQuote AguaLFrontMemberIteration AguaLFrontMemberQuoteComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMemberBodyComplete.
Local Opaque word byte U W B UB add sub eqb.
Theorem member_body_complete p fuel keyName valueName skipName classifyName s:
 lookup p keyName=Some exactKeyEnd ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt ->groupsReady p frontKeyGroups ->
 U(locals s 0%nat)<U(len8(heap s)243) ->
 exists q t,step p(exec p(Datatypes.S(Datatypes.S fuel)))(memberBody keyName valueName classifyName)s=Ok(q,t).
Proof.
 intros Key Value Skip Classify Ready Inside;unfold memberBody;cbn[step evalE bind].
 pose proof(len8_no_larger(heap s)243);pose proof(U_range(locals s 0%nat)).
 destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(locals s 0%nat))ltac:(lia))as[b Read].
 unfold ld8,mapResult,checked;rewrite Read;cbn[bind].
 rewrite member_whitespace;cbn[setLoc locals heap Nat.eqb].
 set(c:=W(UB b)).
 destruct(eqb c(W 32)||(eqb c(W 9)||eqb c(W 13)));cbn[bind].
 - unfold memberIncrement;cbn[step evalE evalBin bind];eauto.
 - cbn[step evalC evalE evalCmp setLoc locals heap Nat.eqb bind].
   destruct(eqb c(W 125));cbn[bind].
   + cbn[step evalArgs evalE setLoc locals heap Nat.eqb bind];eauto.
   + destruct(eqb c(W 44));cbn[bind].
     * unfold memberComma;cbn[step evalC evalE evalCmp setLoc locals heap Nat.eqb bind].
       destruct(negb(eqb(locals s 1%nat)(W 0)));cbn[bind].
       -- rewrite member_fail;cbn[bind];eauto.
       -- unfold memberIncrement;cbn[step evalE evalBin bind];eauto.
     * destruct(eqb c(W 34));cbn[bind].
       -- apply member_quote_complete with(skipName:=skipName);assumption.
       -- rewrite member_fail;eauto.
Qed.
End AguaLFrontMemberBodyComplete.
Print Assumptions AguaLFrontMemberBodyComplete.member_body_complete.
