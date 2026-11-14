(** One complete actual numeric-list payload iteration. Every byte access
    follows the emitted bound guard; all normal branches advance the cursor. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontReadNatCode AguaLFrontRecNatCode AguaLFrontRecNatNumber.
Import ListNotations X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontReadNatCode AguaLFrontRecNatCode AguaLFrontRecNatNumber.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontRecNatBody.
Definition recNatBodyModel s:=
 if U(len8(heap s)243)<=?U(locals s 0%nat)then(Returned[W 0;W 0;W 0],s)else
 let c:=W(UB(getD(B 0)(bytes(heap s)243)(U(locals s 0%nat))))in let ready:=setLoc s 4 c in
 if eqb c(W 93)then(Returned[add(locals s 0%nat)(W 1);locals s 2%nat;locals s 3%nat],ready)else
 if(U(W 48)<=?U c)&&(U c<=?U(W 57))then recNatNumberModel ready else
 (Normal,setLoc ready 0(add(locals s 0%nat)(W 1))).
Local Opaque word byte U W B UB eqb add recNatNumberModel.
Lemma rec_nat_digits s:evalC recNatDigits s=
 Ok((U(W 48)<=?U(locals s 4%nat))&&(U(locals s 4%nat)<=?U(W 57))).
Proof. unfold recNatDigits;cbn[evalC evalE evalCmp bind];destruct(U(W 48)<=?U(locals s 4%nat));reflexivity. Qed.
Theorem rec_nat_body_complete p fuel numName digitsName readName s:
 lookup p numName=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 lookup p readName=Some exactReadNat ->(List.length(bytes(heap s)243)<Datatypes.S(Datatypes.S fuel))%nat ->
 step p(exec p(Datatypes.S(Datatypes.S fuel)))(recNatBody numName readName)s=Ok(recNatBodyModel s).
Proof.
 intros Number Digits Read Enough;unfold recNatBody,recNatBodyModel;cbn[step evalC evalE evalCmp bind].
 destruct(U(len8(heap s)243)<=?U(locals s 0%nat))eqn:Outside;cbn[bind];[reflexivity|].
 apply Z.leb_gt in Outside;pose proof(len8_no_larger(heap s)243);pose proof(U_range(locals s 0%nat)).
 destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(locals s 0%nat))ltac:(lia))as[c At].
 cbn[step evalE bind];unfold ld8,mapResult,checked,getD;rewrite At;cbn[bind].
 cbn[step evalC evalE evalCmp bind setLoc locals Nat.eqb].
 destruct(eqb(W(UB c))(W 93));cbn[bind];[reflexivity|].
 rewrite rec_nat_digits;cbn[setLoc locals Nat.eqb].
 destruct((U(W 48)<=?U(W(UB c)))&&(U(W(UB c))<=?U(W 57)));cbn[bind].
 - apply(rec_nat_number_complete p fuel numName digitsName readName);assumption.
 - reflexivity.
Qed.
Theorem rec_nat_body_progress s q t:recNatBodyModel s=(q,t) ->
 heap t=heap s /\ q<>Broke /\(q=Normal ->
 U(locals s 0%nat)<U(len8(heap s)243) /\ U(locals s 0%nat)<U(locals t 0%nat)).
Proof.
 unfold recNatBodyModel;destruct(U(len8(heap s)243)<=?U(locals s 0%nat))eqn:Outside.
 - intro Run;inversion Run;subst;repeat split;try reflexivity;discriminate.
 - apply Z.leb_gt in Outside.
   set(c:=W(UB(getD(B 0)(bytes(heap s)243)(U(locals s 0%nat))))).
   destruct(eqb c(W 93));[intro Run;inversion Run;subst;repeat split;try reflexivity;discriminate|].
   destruct((U(W 48)<=?U c)&&(U c<=?U(W 57))).
   + intro Run;destruct(rec_nat_number_progress(setLoc s 4 c)q t Run)as[Heap[Kind Progress]].
     split;[exact Heap|split;[exact Kind|intro Normal;split;[exact Outside|exact(Progress Normal)]]].
   + intro Run;inversion Run;subst;split;[reflexivity|split;[discriminate|]].
     intro;split;[exact Outside|cbn[setLoc locals Nat.eqb]].
     rewrite add_unsigned;change(U(W 1))with 1.
     pose proof(U_range(locals s 0%nat));pose proof(U_range(len8(heap s)243)).
     rewrite Z.mod_small by lia;lia.
Qed.
End AguaLFrontRecNatBody.
Print Assumptions AguaLFrontRecNatBody.rec_nat_body_complete.
