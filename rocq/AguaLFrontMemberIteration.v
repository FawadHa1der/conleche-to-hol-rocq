(** One actual next_member loop body: the only continuing transitions consume
    whitespace or a comma. Quoted keys and closing braces return immediately. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSkipCode
 AguaLFrontKeyEndCode AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups
 AguaLFrontMemberCode AguaLFrontMemberQuote.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSkipCode
 AguaLFrontKeyEndCode AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups
 AguaLFrontMemberCode AguaLFrontMemberQuote.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMemberIteration.
Local Opaque word byte U W B UB add sub eqb.
Definition memberPost m next q t := heap t=m /\ match next with
 | MemberDone values=>q=Returned values
 | MemberMore index want=>q=Normal /\ locals t 0%nat=index /\ locals t 1%nat=want end.
Lemma member_whitespace s : evalC memberWhitespace s=
 Ok(eqb(locals s 2%nat)(W 32)||(eqb(locals s 2%nat)(W 9)||eqb(locals s 2%nat)(W 13))).
Proof.
 unfold memberWhitespace;cbn [evalC evalE evalCmp bind].
 destruct(eqb(locals s 2%nat)(W 32)),(eqb(locals s 2%nat)(W 9)),(eqb(locals s 2%nat)(W 13));reflexivity.
Qed.
Theorem member_body_success p fuel keyName valueName skipName classifyName s q t :
 lookup p keyName=Some exactKeyEnd ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt -> groupsReady p frontKeyGroups ->
 (U(locals s 0%nat)<?U(len8(heap s)243))=true ->
 step p(exec p fuel)(memberBody keyName valueName classifyName)s=Ok(q,t) ->
 memberPost(heap s)(memberNext(heap s)(locals s 0%nat)(locals s 1%nat))q t.
Proof.
 intros Key Value Skip Classify Ready Inside Run;unfold memberBody in Run.
 cbn [step evalE bind] in Run.
 destruct(ld8(heap s)243(locals s 0%nat))as[c|err]eqn:Read;cbn [bind] in Run;try discriminate.
 rewrite member_whitespace in Run;cbn [setLoc locals heap Nat.eqb] in Run.
 unfold memberNext;rewrite Inside.
 assert(Byte:c=W(UB(getD(B 0)(bytes(heap s)243)(U(locals s 0%nat))))).
 { unfold ld8,mapResult,checked in Read;destruct(getZ(bytes(heap s)243)(U(locals s 0%nat)))eqn:Get;
   cbn [bind] in Read;try discriminate;unfold getD;rewrite Get;inversion Read;reflexivity. }
 rewrite <-Byte;destruct(eqb c(W 32)||(eqb c(W 9)||eqb c(W 13)))eqn:Space;cbn [bind] in Run.
 - unfold memberIncrement in Run;cbn [step evalE evalBin setLoc locals heap Nat.eqb bind] in Run.
   inversion Run;subst;repeat split;reflexivity.
 - cbn [step evalC evalE evalCmp setLoc locals heap Nat.eqb bind] in Run.
   destruct(eqb c(W 125))eqn:Close;cbn [bind] in Run.
   + cbn [step evalArgs evalE setLoc locals heap Nat.eqb bind] in Run;inversion Run;subst;split;reflexivity.
   + destruct(eqb c(W 44))eqn:Comma;cbn [bind] in Run.
     * unfold memberComma in Run;cbn [step evalC evalE evalCmp setLoc locals heap Nat.eqb bind] in Run.
       destruct(negb(eqb(locals s 1%nat)(W 0)))eqn:Want;cbn [bind] in Run.
       -- rewrite member_fail in Run;cbn [bind] in Run;inversion Run;subst;split;reflexivity.
       -- unfold memberIncrement in Run;cbn [step evalE evalBin setLoc locals heap Nat.eqb bind] in Run.
          inversion Run;subst;repeat split;reflexivity.
     * destruct(eqb c(W 34))eqn:Quote;cbn [bind] in Run.
       -- destruct(member_quote_success p fuel keyName valueName skipName classifyName _ q t
          Key Value Skip Classify Ready Run)as[Return Heap].
          cbn [setLoc locals heap Nat.eqb] in Return,Heap;split;assumption.
       -- rewrite member_fail in Run;inversion Run;subst;split;reflexivity.
Qed.
Print Assumptions member_body_success.
End AguaLFrontMemberIteration.
