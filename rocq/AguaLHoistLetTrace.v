(** Let traversal derives its three actual calls from both packed fields
    and the following body word, preserving that record across each call. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaPackKey
 AguaLFrontIdGet AguaLExprViewCases AguaLHoistFrame AguaLHoistPairTrace AguaLHoistOtherCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaPackKey
 AguaLFrontIdGet AguaLExprViewCases AguaLHoistFrame AguaLHoistPairTrace AguaLHoistOtherCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistLetTrace.
Local Opaque U W ld64 half32b add mul.
Theorem tail p k walkName s signal final:
 (forall args start values last,invoke p k walkName args start=Ok(values,last)->HoistFrame(heap start)(heap last))->
 step p k(letTail walkName)s=Ok(signal,final)->
 exists values1 after1 values2 after2 values3 after3,
 invoke p k walkName(walkArgs(keyLow(doubleWord(heap s)20(locals s 7)(locals s 8)))s)s=Ok(values1,after1)/\
 invoke p k walkName
  [keyHigh(doubleWord(heap s)20(locals s 7)(locals s 8));locals s 1;locals s 2;locals s 3;locals s 4;walkCount values1;locals s 6]
  (setLoc after1 5(walkCount values1))=Ok(values2,after2)/\
 invoke p k walkName
  [nextWord(heap s)20(locals s 7)(locals s 8);locals s 1;locals s 2;locals s 3;locals s 4;walkCount values2;locals s 6]
  (setLoc after2 5(walkCount values2))=Ok(values3,after3)/\
 signal=Returned[walkCount values3]/\final=setLoc after3 5(walkCount values3)/\HoistFrame(heap s)(heap final).
Proof.
 intros Frame Run;unfold letTail,walkCall,nextIndex,doubleIndex in Run;cbn[step evalArgs evalE evalBin bind]in Run.
 destruct(ld64(heap s)(tierA 20(locals s 7))(mul(locals s 8)(W 2)))as[packed|error]eqn:Read;cbn[bind]in Run;[|discriminate].
 destruct(invoke p k walkName[half32b false packed;locals s 1;locals s 2;locals s 3;locals s 4;locals s 5;locals s 6]s)
 as[[values1 after1]|error]eqn:First;cbn[bind]in Run;[|discriminate].
 pose proof(@invoke_locals p k walkName _ _ _ _ First)as FirstLocals;pose proof(Frame _ _ _ _ First)as FirstFrame.
 cbn[step evalArgs evalE evalBin bind setLocs setLoc locals Nat.eqb hd tl heap]in Run;rewrite FirstLocals in Run.
 Local Transparent ld64.
 assert(Array1:words(heap after1)(tierA 20(locals s 7))=words(heap s)(tierA 20(locals s 7))).
 { apply(hoist_frame_arrays _ _ FirstFrame);[cbn[arr tierA];lia|intro E;apply(f_equal arr)in E;discriminate]. }
 assert(ReadAgain:ld64(heap after1)(tierA 20(locals s 7))(mul(locals s 8)(W 2))=Ok packed)by(unfold ld64;rewrite Array1;exact Read).
 Local Opaque ld64.
 rewrite ReadAgain in Run;cbn[bind]in Run.
 destruct(invoke p k walkName[half32b true packed;locals s 1;locals s 2;locals s 3;locals s 4;hd(W 0)values1;locals s 6]
 (setLoc after1 5(hd(W 0)values1)))as[[values2 after2]|error]eqn:Second;cbn[bind]in Run;[|discriminate].
 pose proof(@invoke_locals p k walkName _ _ _ _ Second)as SecondLocals;pose proof(Frame _ _ _ _ Second)as SecondFrame.
 cbn[step evalArgs evalE evalBin bind setLocs setLoc locals Nat.eqb hd tl heap]in Run;rewrite SecondLocals in Run.
 cbn[setLoc locals Nat.eqb]in Run;rewrite FirstLocals in Run.
 destruct(ld64(heap after2)(tierA 20(locals s 7))(add(mul(locals s 8)(W 2))(W 1)))as[body|error]eqn:Body;cbn[bind]in Run;[|discriminate].
 destruct(invoke p k walkName[body;locals s 1;locals s 2;locals s 3;locals s 4;hd(W 0)values2;locals s 6]
 (setLoc after2 5(hd(W 0)values2)))as[[values3 after3]|error]eqn:Third;cbn[bind]in Run;[|discriminate].
 cbn[step evalArgs evalE bind setLocs setLoc locals Nat.eqb hd tl]in Run;injection Run as Signal Output;subst signal final.
 pose proof(front_id_ld64 _ _ _ _ Read)as Packed;pose proof(front_id_ld64 _ _ _ _ Body)as BodyValue.
 assert(Array2:words(heap after2)(tierA 20(locals s 7))=words(heap after1)(tierA 20(locals s 7))).
 { apply(hoist_frame_arrays _ _ SecondFrame);[cbn[arr tierA];lia|intro E;apply(f_equal arr)in E;discriminate]. }
 unfold readWord in BodyValue;rewrite Array2,Array1 in BodyValue.
 change(readWord(heap s)(tierA 20(locals s 7))(add(mul(locals s 8)(W 2))(W 1))=body)in BodyValue.
 exists values1,after1,values2,after2,values3,after3;unfold walkArgs,doubleWord,nextWord.
 rewrite Packed,BodyValue;rewrite half_low in First;rewrite half_high in Second.
 split;[exact First|split;[exact Second|split;[exact Third|]]].
 split;[reflexivity|split;[reflexivity|]].
 eapply(AguaLHoistFrame.trans(heap s)(heap after1));[exact FirstFrame|].
 eapply(AguaLHoistFrame.trans(heap after1)(heap after2));[exact SecondFrame|exact(Frame _ _ _ _ Third)].
Qed.
End AguaLHoistLetTrace.
Print Assumptions AguaLHoistLetTrace.tail.
