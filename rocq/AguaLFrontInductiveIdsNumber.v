(** Every actual decimal branch derives its scanners and physical append
    from the exact original callees, including both rejecting guards. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNumEndExecution AguaLFrontReadNatCode AguaLFrontReadNatExecution AguaLFrontReadNatValue
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkPushAny
 AguaLFrontInductiveIdsCode AguaLFrontInductiveIdsRead AguaLFrontInductiveIdsPost.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNumEndExecution AguaLFrontReadNatCode AguaLFrontReadNatExecution AguaLFrontReadNatValue
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkPushAny
 AguaLFrontInductiveIdsCode AguaLFrontInductiveIdsRead AguaLFrontInductiveIdsPost.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveIdsNumber.
Record IndIdsLookups p numName digitsName readName pushName allocate:Prop:=IndIdsLookupsIntro{
 indIdsNumLookup:lookup p numName=Some(exactNumEnd digitsName);
 indIdsDigitsLookup:lookup p digitsName=Some(exactSkip decimalClasses);
 indIdsReadLookup:lookup p readName=Some exactReadNat;
 indIdsPushLookup:lookup p pushName=Some(exactWorkPush 71 allocate);
 indIdsAllocateLookup:lookup p allocate=Some(exactWorkAlloc 71)}.
Definition indIdsNumberNext m cursor:=
 let ending:=numEndValue m cursor in if U ending<=?U cursor then None else
 let id:=readNatValue m cursor ending in if eqb id(W 18446744073709551615)then None else Some(IndIdsEmit ending id).
Local Opaque U W add readNatValue numEndValue.
Theorem ind_ids_number p fuel numName digitsName readName pushName allocate s signal final:
 IndIdsLookups p numName digitsName readName pushName allocate->WorkReady(heap s)71->
 step p(exec p fuel)(indIdsNumber numName readName pushName)s=Ok(signal,final)->
 exists next,indIdsNumberNext(heap s)(locals s 1)=Some next/\IndIdsResult s signal final next/\IndIdsKeep s final.
Proof.
 intros[Num Digits Read Push Alloc]Ready Run;cbn[indIdsNumber step evalE evalArgs bind]in Run.
 destruct(invoke p(exec p fuel)numName[locals s 1]s)as[[values after]|error]eqn:NumCall;cbn[bind]in Run;[|discriminate].
 destruct(num_end_invoke p fuel numName digitsName s(locals s 1)values after Num Digits NumCall)as[Values Same].
 subst values after;cbn[setLocs hd tl step evalC evalE evalCmp bind setLoc locals Nat.eqb]in Run.
 unfold indIdsNumberNext;destruct(U(numEndValue(heap s)(locals s 1))<=?U(locals s 1))eqn:End;cbn[bind]in Run;[discriminate|].
 cbn[step evalArgs evalE bind setLoc heap locals Nat.eqb]in Run.
 destruct(invoke p(exec p fuel)readName[locals s 1;numEndValue(heap s)(locals s 1)]
 (setLoc s 5(numEndValue(heap s)(locals s 1))))as[[values after]|error]eqn:ReadCall;cbn[bind]in Run;[|discriminate].
 destruct(read_nat_invoke p fuel readName(setLoc s 5(numEndValue(heap s)(locals s 1)))
 (locals s 1)(numEndValue(heap s)(locals s 1))values after Read ReadCall)as[value[Value[Values Same]]].
 apply read_nat_model_value in Value;cbn[heap setLoc]in Value;subst value values after.
 cbn[setLocs hd tl step evalC evalE evalCmp bind setLoc locals Nat.eqb]in Run.
 destruct(eqb(readNatValue(heap s)(locals s 1)(numEndValue(heap s)(locals s 1)))(W 18446744073709551615))eqn:Sentinel;
 cbn[step evalE evalArgs bind]in Run;[discriminate|].
 set(ready:=setLoc(setLoc s 5(numEndValue(heap s)(locals s 1)))6
 (readNatValue(heap s)(locals s 1)(numEndValue(heap s)(locals s 1))))in *.
 change(locals ready 6)with(readNatValue(heap s)(locals s 1)(numEndValue(heap s)(locals s 1)))in Run.
 destruct(invoke p(exec p fuel)pushName[readNatValue(heap s)(locals s 1)(numEndValue(heap s)(locals s 1))]ready)
 as[[values after]|error]eqn:PushCall;cbn[bind]in Run;[|discriminate].
 destruct(work_push_success p fuel pushName allocate 71 ready
 (readNatValue(heap s)(locals s 1)(numEndValue(heap s)(locals s 1)))values after Push Alloc Ready PushCall)
 as(Locals & fresh & Values & Fresh & Header & Stored & AfterReady & Frame & Prefix);subst values.
 cbn[setLocs hd tl step evalE evalBin bind setLoc heap locals Nat.eqb]in Run.
 rewrite Locals in Run;cbn[ready locals setLoc Nat.eqb]in Run.
 injection Run as Signal Final;subst signal final.
 eexists;split;[reflexivity|split].
 - cbn[IndIdsResult locals setLoc heap Nat.eqb];cbn[ready locals setLoc Nat.eqb].
   split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
   split;[exact AfterReady|split;[exact Frame|exists fresh;repeat split;assumption]].
 - unfold IndIdsKeep;cbn[locals setLoc Nat.eqb];rewrite Locals;reflexivity.
Qed.
End AguaLFrontInductiveIdsNumber.
Print Assumptions AguaLFrontInductiveIdsNumber.ind_ids_number.
