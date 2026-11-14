(** Constructed numeric payload step of rec_nat_list. The real num_end
    result bounds the reached read_nat interval and preserves its sentinel. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontMatchSafe AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNumEndComplete AguaLFrontNumEndBounds AguaLFrontReadNatCode AguaLFrontReadNatValue
 AguaLFrontReadNatInvocation AguaLFrontRecNatCode AguaLFrontRecNatSave.
Import ListNotations X64Words AguaL AguaLFrontMatchSafe AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontNumEndComplete AguaLFrontNumEndBounds AguaLFrontReadNatCode AguaLFrontReadNatValue
 AguaLFrontReadNatInvocation AguaLFrontRecNatCode AguaLFrontRecNatSave.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontRecNatNumber.
Definition recNatNumberModel s:=
 let ending:=numEndValue(heap s)(locals s 0%nat)in
 let ready:=setLoc s 5 ending in
 if U ending<=?U(locals s 0%nat)then(Returned[W 0;W 0;W 0],ready)else
 (Normal,recNatSaved(setLoc ready 6(readNatValue(heap s)(locals s 0%nat)ending))).
Local Opaque word byte U W eqb numEndValue readNatValue recNatSaved.
Theorem rec_nat_number_complete p fuel numName digitsName readName s:
 lookup p numName=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 lookup p readName=Some exactReadNat ->U(locals s 0%nat)<U(len8(heap s)243) ->
 (List.length(bytes(heap s)243)<Datatypes.S(Datatypes.S fuel))%nat ->
 step p(exec p(Datatypes.S(Datatypes.S fuel)))(recNatNumber numName readName)s=Ok(recNatNumberModel s).
Proof.
 intros Number Digits Read Inside Enough;unfold recNatNumber,recNatNumberModel;cbn[step evalArgs evalE bind].
 rewrite(num_end_complete p fuel numName digitsName s(locals s 0%nat)Number Digits).
 cbn[bind setLocs hd tl step evalC evalE evalCmp setLoc locals Nat.eqb].
 destruct(U(numEndValue(heap s)(locals s 0%nat))<=?U(locals s 0%nat))eqn:Progress;cbn[bind];[reflexivity|].
 apply Z.leb_gt in Progress;pose proof(num_end_word_bounds(heap s)(locals s 0%nat)Inside)as End.
 pose proof(len8_no_larger(heap s)243)as Length;pose proof(U_range(locals s 0%nat))as Index.
 cbn[step evalArgs evalE bind setLoc locals Nat.eqb].
 rewrite(read_nat_invocation_complete p(Datatypes.S(Datatypes.S fuel))readName
 (setLoc s 5(numEndValue(heap s)(locals s 0%nat)))(locals s 0%nat)(numEndValue(heap s)(locals s 0%nat))Read
 ltac:(cbn[heap setLoc];lia)ltac:(apply Nat2Z.inj_lt;rewrite Z2Nat.id by lia;lia)).
 cbn[bind setLocs hd tl];apply rec_nat_save.
Qed.
Theorem rec_nat_number_progress s q t:recNatNumberModel s=(q,t) ->
 heap t=heap s /\ q<>Broke /\(q=Normal ->U(locals s 0%nat)<U(locals t 0%nat)).
Proof.
 unfold recNatNumberModel;destruct(U(numEndValue(heap s)(locals s 0%nat))<=?U(locals s 0%nat))eqn:Test.
 - intro Run;inversion Run;subst;repeat split;try reflexivity;discriminate.
 - intro Run;inversion Run;subst;destruct(rec_nat_saved_frame
   (setLoc(setLoc s 5(numEndValue(heap s)(locals s 0%nat)))6
   (readNatValue(heap s)(locals s 0%nat)(numEndValue(heap s)(locals s 0%nat)))))as[Heap Cursor].
   split;[exact Heap|split;[discriminate|intro;rewrite Cursor;cbn[setLoc locals Nat.eqb];apply Z.leb_gt;exact Test]].
Qed.
End AguaLFrontRecNatNumber.
Print Assumptions AguaLFrontRecNatNumber.rec_nat_number_complete.
