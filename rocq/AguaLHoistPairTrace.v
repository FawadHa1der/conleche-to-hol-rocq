(** Actual pair-arm execution visits the low then high physical child.
    The first recursive call preserves the source field used by the second. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaPackKey
 AguaLFrontIdGet AguaLExprViewCases AguaLHoistFrame AguaLHoistPairCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaPackKey
 AguaLFrontIdGet AguaLExprViewCases AguaLHoistFrame AguaLHoistPairCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistPairTrace.
Definition walkArgs key s:= [key;locals s 1;locals s 2;locals s 3;locals s 4;locals s 5;locals s 6].
Definition walkCount values:=hd (W 0) values.
Local Opaque U W ld64 half32b.
Theorem tail p k array walkName s signal final:
 (array<75)%nat->array<>1%nat->
 (forall args start values last,invoke p k walkName args start=Ok(values,last)->HoistFrame(heap start)(heap last))->
 step p k(pairTail array walkName)s=Ok(signal,final)->
 exists firstValues middle secondValues last,
 invoke p k walkName(walkArgs(keyLow(readWord(heap s)(tierA array(locals s 7))(locals s 8)))s)s=Ok(firstValues,middle)/\
 invoke p k walkName
  [keyHigh(readWord(heap s)(tierA array(locals s 7))(locals s 8));locals s 1;locals s 2;locals s 3;locals s 4;walkCount firstValues;locals s 6]
  (setLoc middle 5(walkCount firstValues))=Ok(secondValues,last)/\
 signal=Returned[walkCount secondValues]/\final=setLoc last 5(walkCount secondValues)/\
 HoistFrame(heap s)(heap final).
Proof.
 intros Array Other Frame Run;unfold pairTail in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(ld64(heap s)(tierA array(locals s 7))(locals s 8))as[packed|error]eqn:Read;cbn[bind]in Run;[|discriminate].
 destruct(invoke p k walkName[half32b false packed;locals s 1;locals s 2;locals s 3;locals s 4;locals s 5;locals s 6]s)
 as[[firstValues middle]|error]eqn:First;cbn[bind]in Run;[|discriminate].
 pose proof(@invoke_locals p k walkName _ _ _ _ First)as FirstLocals.
 pose proof(Frame _ _ _ _ First)as FirstFrame.
 cbn[step evalArgs evalE bind setLocs setLoc locals Nat.eqb hd tl heap]in Run;rewrite FirstLocals in Run.
 Local Transparent ld64.
 assert(ReadAgain:ld64(heap middle)(tierA array(locals s 7))(locals s 8)=Ok packed).
 { unfold ld64;rewrite(hoist_frame_arrays _ _ FirstFrame(tierA array(locals s 7))Array).
   - exact Read.
   - intro Same;apply(f_equal arr)in Same;exact(Other Same). }
 Local Opaque ld64.
 rewrite ReadAgain in Run;cbn[bind]in Run.
 destruct(invoke p k walkName[half32b true packed;locals s 1;locals s 2;locals s 3;locals s 4;hd(W 0)firstValues;locals s 6]
 (setLoc middle 5(hd(W 0)firstValues)))as[[secondValues last]|error]eqn:Second;cbn[bind]in Run;[|discriminate].
 cbn[step evalArgs evalE bind setLocs setLoc locals Nat.eqb hd tl]in Run;injection Run as Signal Output.
 subst signal final;exists firstValues,middle,secondValues,last.
 pose proof(front_id_ld64 _ _ _ _ Read)as Packed;rewrite half_low in First;rewrite half_high in Second;rewrite Packed.
 split;[exact First|split;[exact Second|]].
 split;[reflexivity|split;[reflexivity|]].
 eapply(AguaLHoistFrame.trans(heap s)(heap middle));[exact FirstFrame|exact(Frame _ _ _ _ Second)].
Qed.
End AguaLHoistPairTrace.
Print Assumptions AguaLHoistPairTrace.tail.
