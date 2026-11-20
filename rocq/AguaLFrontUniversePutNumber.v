(** The original decimal branch derives all child-call results from their
    exact code. It resolves the actual source ID, then writes its handle. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontUniversePutCode AguaLFrontUniversePutModel
 AguaLFrontUniversePutWrites AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNumEndExecution
 AguaLFrontReadNatCode AguaLFrontReadNatExecution AguaLFrontReadNatValue AguaLFrontIdValue AguaLFrontIdLookup
 AguaLFrontIdGet AguaLArenaMemoLayout AguaLArenaMemoFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontUniversePutCode AguaLFrontUniversePutModel
 AguaLFrontUniversePutWrites AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNumEndExecution
 AguaLFrontReadNatCode AguaLFrontReadNatExecution AguaLFrontReadNatValue AguaLFrontIdValue AguaLFrontIdLookup
 AguaLFrontIdGet AguaLArenaMemoLayout AguaLArenaMemoFindCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniversePutNumber.
Record UniversePutLookups p numName digitsName readName getName findName:Prop:=UniversePutLookupsIntro{
 universePutNumLookup:lookup p numName=Some(exactNumEnd digitsName);
 universePutDigitsLookup:lookup p digitsName=Some(exactSkip decimalClasses);
 universePutReadLookup:lookup p readName=Some exactReadNat;
 universePutGetLookup:lookup p getName=Some(exactFrontIdGet 65(W 71)73 findName);
 universePutFindLookup:lookup p findName=Some(exactMemoFind(MemoSchema 73(W 66))) }.
Local Opaque U W add universePutFinish universePutAppend frontIdValue readNatValue numEndValue.
Theorem universe_put_number p fuel numName digitsName readName getName findName s signal final:
 UniversePutLookups p numName digitsName readName getName findName->
 step p(exec p fuel)(universePutNumber numName readName getName)s=Ok(signal,final)->
 exists next,universePutNumberModel(heap s)(locals s 2)(locals s 8)(locals s 9)(locals s 1)(locals s 3)=Some next /\
 UniversePutResult s signal final next /\UniversePutKeep s final.
Proof.
 intros[Num Digits Read Get Find]Run;cbn[universePutNumber step evalE evalArgs bind]in Run.
 destruct(invoke p(exec p fuel)numName[locals s 1]s)as[[values after]|error]eqn:NumCall;
 cbn[bind]in Run;[|discriminate].
 destruct(num_end_invoke p fuel numName digitsName s(locals s 1)values after Num Digits NumCall)as[Values Same].
 subst values after;cbn[setLocs hd tl step evalC evalE evalCmp bind setLoc locals Nat.eqb]in Run.
 unfold universePutNumberModel.
 destruct(U(numEndValue(heap s)(locals s 1))<=?U(locals s 1))eqn:End;
 cbn[bind]in Run.
 - destruct(step p(exec p fuel)universePutFinish(setLoc s 5(numEndValue(heap s)(locals s 1))))as[[r middle]|error]eqn:Finish;
   cbn[bind]in Run;[|discriminate].
   destruct(universe_put_finish p(exec p fuel)(setLoc s 5(numEndValue(heap s)(locals s 1)))r middle Finish)
    as[Model[Returned Keep]].
   subst r;cbn[bind]in Run;injection Run as Signal Output;subst signal final.
   eexists;split;[exact Model|split;[split;reflexivity|]].
   intros j InJ;rewrite(Keep j InJ);cbn in InJ;repeat destruct InJ as[<-|InJ];try contradiction;reflexivity.
 - cbn[step evalArgs evalE bind setLoc heap locals Nat.eqb]in Run.
   destruct(invoke p(exec p fuel)readName[locals s 1;numEndValue(heap s)(locals s 1)]
    (setLoc s 5(numEndValue(heap s)(locals s 1))))as[[values after]|error]eqn:ReadCall;
   cbn[bind]in Run;[|discriminate].
   destruct(read_nat_invoke p fuel readName(setLoc s 5(numEndValue(heap s)(locals s 1)))
    (locals s 1)(numEndValue(heap s)(locals s 1))values after Read ReadCall)as[value[Value[Values Same]]].
   apply read_nat_model_value in Value;cbn[heap setLoc]in Value;subst value values after.
   cbn[setLocs hd tl step evalC evalE evalCmp bind setLoc locals Nat.eqb]in Run.
   destruct(eqb(readNatValue(heap s)(locals s 1)(numEndValue(heap s)(locals s 1)))(W 18446744073709551615))eqn:Sentinel;
   cbn[step evalE evalArgs bind]in Run;[discriminate|].
   set(ready:=setLoc(setLoc s 5(numEndValue(heap s)(locals s 1)))6
    (readNatValue(heap s)(locals s 1)(numEndValue(heap s)(locals s 1))))in *.
   change(locals ready 6)with(readNatValue(heap s)(locals s 1)(numEndValue(heap s)(locals s 1)))in Run.
   destruct(invoke p(exec p fuel)getName[readNatValue(heap s)(locals s 1)(numEndValue(heap s)(locals s 1))]ready)
    as[[values after]|error]eqn:GetCall;cbn[bind]in Run;[|discriminate].
   destruct(front_id_lookup_invoke p fuel getName 65(W 71)(MemoSchema 73(W 66))findName ready
    (readNatValue(heap s)(locals s 1)(numEndValue(heap s)(locals s 1)))values after Get Find GetCall)
    as[Same[value[Values Found]]].
   subst after values;cbn[setLocs hd tl]in Run;cbn[ready heap setLoc]in Found;rewrite Found.
   set(stored:=setLoc ready 7 value)in *.
   destruct(universe_put_append p(exec p fuel)stored signal final Run)
    as[next[Model[Result Keep]]].
   exists next;split;[exact Model|split].
   + destruct next;exact Result.
   + intros j InJ;rewrite(Keep j InJ);cbn in InJ;repeat destruct InJ as[<-|InJ];try contradiction;reflexivity.
Qed.
End AguaLFrontUniversePutNumber.
Print Assumptions AguaLFrontUniversePutNumber.universe_put_number.
