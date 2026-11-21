(** Complete actual ifl_ids iteration: close/EOF exits, exact skipped-byte
    progress and decimal append are derived from the original control flow. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontNumEndCode AguaLFrontReadNatValue
 AguaLFrontInductiveWorkCode AguaLFrontInductiveIdsCode AguaLFrontInductiveIdsRead AguaLFrontInductiveIdsPost AguaLFrontInductiveIdsNumber.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontNumEndCode AguaLFrontReadNatValue
 AguaLFrontInductiveWorkCode AguaLFrontInductiveIdsCode AguaLFrontInductiveIdsRead AguaLFrontInductiveIdsPost AguaLFrontInductiveIdsNumber.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveIdsIteration.
Local Opaque U W add indIdsFinish indIdsNumber
 numEndValue readNatValue.
Theorem ind_ids_iteration p fuel numName digitsName readName pushName allocate s signal final:
 IndIdsLookups p numName digitsName readName pushName allocate->WorkReady(heap s)71->
 step p(exec p fuel)(indIdsIteration numName readName pushName)s=Ok(signal,final)->
 exists next,indIdsNext(heap s)(locals s 1)=Some next/\IndIdsResult s signal final next/\IndIdsKeep s final.
Proof.
 intros Lookup Ready Run;cbn[indIdsIteration step evalE evalC evalCmp bind]in Run.
 unfold indIdsNext;destruct(U(len8(heap s)243)<=?U(locals s 1))eqn:End;cbn[bind]in Run.
 - cbn[indIdsFinish step evalE evalArgs bind]in Run;injection Run as Signal Final;subst signal final.
   exists IndIdsDone;split;[reflexivity|split;[split;reflexivity|reflexivity]].
 - cbn[step evalE bind]in Run;unfold ld8 in Run.
   destruct(getZ(bytes(heap s)243)(U(locals s 1)))as[b|]eqn:Byte;cbn[mapResult checked bind]in Run;[|discriminate].
   unfold getD;rewrite Byte;cbn[step evalE evalC evalCmp setLoc heap locals Nat.eqb bind]in Run.
   destruct(eqb(W(UB b))(W 93))eqn:Close;cbn[bind]in Run.
   + cbn[indIdsFinish step evalE evalArgs bind locals setLoc Nat.eqb]in Run;injection Run as Signal Final;subst signal final.
     exists IndIdsDone;split;[reflexivity|split;[split;reflexivity|reflexivity]].
   + cbn[step evalC evalE evalCmp bind setLoc locals Nat.eqb]in Run.
     destruct(U(W 48)<=?U(W(UB b)))eqn:Low;cbn[bind andb]in Run|-*.
     * destruct(U(W(UB b))<=?U(W 57))eqn:High;cbn[bind]in Run|-*.
       -- destruct(ind_ids_number p fuel numName digitsName readName pushName allocate(setLoc s 4(W(UB b)))
           signal final Lookup Ready Run)as[next[Model[Result Keep]]].
          exists next;split.
          ++ unfold indIdsNumberNext in Model;cbn[heap setLoc locals Nat.eqb]in Model;exact Model.
          ++ split;[destruct next;exact Result|exact Keep].
       -- cbn[step evalE evalBin bind setLoc locals Nat.eqb]in Run;injection Run as Signal Final;subst signal final.
          exists(IndIdsSkip(add(locals s 1)(W 1)));split;[reflexivity|split;[repeat split;reflexivity|reflexivity]].
     * cbn[step evalE evalBin bind setLoc locals Nat.eqb]in Run;injection Run as Signal Final;subst signal final.
       exists(IndIdsSkip(add(locals s 1)(W 1)));split;[reflexivity|split;[repeat split;reflexivity|reflexivity]].
Qed.
End AguaLFrontInductiveIdsIteration.
Print Assumptions AguaLFrontInductiveIdsIteration.ind_ids_iteration.
