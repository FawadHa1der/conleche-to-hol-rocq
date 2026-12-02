(** Projection execution notes its stored name before walking its child.
    The actual name-note call preserves the packed expression record. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaPackKey
 AguaLFrontIdGet AguaLExprViewCases AguaLHoistFrame AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistOtherCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaPackKey
 AguaLFrontIdGet AguaLExprViewCases AguaLHoistFrame AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistOtherCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistProjTrace.
Local Opaque U W ld64 half32b add mul.
Theorem tail p k noteName walkName s signal final:
 (forall name args start values last,(name=noteName\/name=walkName)->invoke p k name args start=Ok(values,last)->HoistFrame(heap start)(heap last))->
 step p k(projTail noteName walkName)s=Ok(signal,final)->
 exists firstValues middle secondValues last,
 invoke p k noteName[keyLow(doubleWord(heap s)31(locals s 7)(locals s 8));locals s 1;locals s 2;locals s 3;locals s 4;locals s 5]s=Ok(firstValues,middle)/\
 invoke p k walkName
  [keyHigh(doubleWord(heap s)31(locals s 7)(locals s 8));locals s 1;locals s 2;locals s 3;locals s 4;walkCount firstValues;locals s 6]
  (setLoc middle 5(walkCount firstValues))=Ok(secondValues,last)/\
 signal=Returned[walkCount secondValues]/\final=setLoc last 5(walkCount secondValues)/\
 HoistFrame(heap s)(heap final).
Proof.
 intros Frame Run;unfold projTail,noteCall,walkCall,doubleIndex in Run;cbn[step evalArgs evalE evalBin bind]in Run.
 destruct(ld64(heap s)(tierA 31(locals s 7))(mul(locals s 8)(W 2)))as[packed|error]eqn:Read;cbn[bind]in Run;[|discriminate].
 destruct(invoke p k noteName[half32b false packed;locals s 1;locals s 2;locals s 3;locals s 4;locals s 5]s)
 as[[firstValues middle]|error]eqn:First;cbn[bind]in Run;[|discriminate].
 pose proof(@invoke_locals p k noteName _ _ _ _ First)as FirstLocals.
 pose proof(Frame _ _ _ _ _ (or_introl eq_refl) First)as FirstFrame.
 cbn[step evalArgs evalE evalBin bind setLocs setLoc locals Nat.eqb hd tl heap]in Run;rewrite FirstLocals in Run.
 Local Transparent ld64.
 assert(ReadAgain:ld64(heap middle)(tierA 31(locals s 7))(mul(locals s 8)(W 2))=Ok packed).
 { unfold ld64;rewrite(hoist_frame_arrays _ _ FirstFrame(tierA 31(locals s 7))ltac:(cbn[arr tierA];lia)).
   - exact Read.
   - intro Same;apply(f_equal arr)in Same;discriminate. }
 Local Opaque ld64.
 rewrite ReadAgain in Run;cbn[bind]in Run.
 destruct(invoke p k walkName[half32b true packed;locals s 1;locals s 2;locals s 3;locals s 4;hd(W 0)firstValues;locals s 6]
 (setLoc middle 5(hd(W 0)firstValues)))as[[secondValues last]|error]eqn:Second;cbn[bind]in Run;[|discriminate].
 cbn[step evalArgs evalE evalBin bind setLocs setLoc locals Nat.eqb hd tl]in Run;injection Run as Signal Output.
 subst signal final;exists firstValues,middle,secondValues,last.
 unfold doubleWord;pose proof(front_id_ld64 _ _ _ _ Read)as Packed;rewrite half_low in First;rewrite half_high in Second;rewrite Packed.
 split;[exact First|split;[exact Second|]].
 split;[reflexivity|split;[reflexivity|]].
 eapply(AguaLHoistFrame.trans(heap s)(heap middle));[exact FirstFrame|exact(Frame _ _ _ _ _ (or_intror eq_refl) Second)].
Qed.
End AguaLHoistProjTrace.
Print Assumptions AguaLHoistProjTrace.tail.
