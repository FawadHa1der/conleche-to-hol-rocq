(** Original nat_op_pins allocation and its three actual source calls.
    Successful execution supplies the capacity and nonwrapping facts. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLIwAlloc AguaLPinAt AguaLPinVectorWrites AguaLNatPinsA AguaLNatPinsB AguaLNatPinsC.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLIwAlloc AguaLPinVectorWrites.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNatPins.
Definition pinsBody allocName aName bName cName:=
 Seq(Call[0%nat]allocName[Const(W 21)])
 (Seq(Call[1%nat]aName[Var 0])
 (Seq(Call[1%nat]bName[Binary BAdd(Var 0)(Const(W 8))])
 (Seq(Call[1%nat]cName[Binary BAdd(Var 0)(Const(W 15))])
 (Return[Var 0])))).
Definition exactPins allocName aName bName cName:=FunDecl 0 2(pinsBody allocName aName bName cName).
Local Opaque U W add set64 readWord invoke exec.
Theorem execution p fuel selfName allocName aName bName cName pinName s values final:
 lookup p selfName=Some(exactPins allocName aName bName cName)->
 lookup p allocName=Some exactIwAlloc->
 lookup p aName=Some(AguaLNatPinsA.exactPinBlock pinName)->
 lookup p bName=Some(AguaLNatPinsB.exactPinBlock pinName)->
 lookup p cName=Some(AguaLNatPinsC.exactPinBlock pinName)->
 lookup p pinName=Some AguaLPinAt.exactPinAt->
 invoke p(exec p fuel)selfName[]s=Ok(values,final)->
 exists base first second,
 values=[base]/\locals final=locals s/\base=readWord(heap s)(tier0 1)(W 200)/\
 U base+21<=Z.of_nat(List.length(words(heap s)(tier0 200)))/\U base+21<wordModulus/\
 bound(W 200)(words(heap s)(tier0 1))=true/\
 Writes base 0(AguaLNatPinsA.pinValues(iwAllocMemory(heap s)base(W 21)))
  (iwAllocMemory(heap s)base(W 21))first/\
 Writes(add base(W 8))0(AguaLNatPinsB.pinValues first)first second/\
 Writes(add base(W 15))0(AguaLNatPinsC.pinValues second)second(heap final).
Proof.
 intros Lookup AllocLookup ALookup BLookup CLookup PinLookup Run.
 destruct(@invoke_body p(exec p fuel)selfName(exactPins allocName aName bName cName)[]s values final Lookup Run)
 as[signal[last[Body[Values Final]]]].
 destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(pinsBody allocName aName bName cName)(State(heap s)(localsInit[]))=Ok(signal,last))in Body.
 cbn[pinsBody step evalE evalArgs evalBin bind heap locals localsInit nth]in Body.
 match type of Body with
 |context[invoke p(exec p fuel)allocName[W 21]?start]=>
  destruct(invoke p(exec p fuel)allocName[W 21]start)as[[returned middle]|failure]eqn:Call;cbn[bind]in Body;[|discriminate];
  destruct(iw_alloc_execution p fuel allocName start(W 21)returned middle AllocLookup Call)
   as[base[Returned[Base[Middle[Room[NoWrap Header]]]]]];
  subst returned middle;cbn[step evalE evalArgs evalBin bind setLocs setLoc heap locals hd tl Nat.eqb]in Body
 end.
 match type of Body with
 |context[invoke p(exec p fuel)aName[base]?start]=>
  destruct(invoke p(exec p fuel)aName[base]start)as[[returned middle]|failure]eqn:CallA;cbn[bind]in Body;[|discriminate];
  destruct(AguaLNatPinsA.execution p fuel aName pinName base start returned middle ALookup PinLookup CallA)
   as[Returned[Locals WritesA]];
  subst returned;destruct middle as[first firstLocals];cbn[heap locals]in Locals,WritesA;subst firstLocals;
  cbn[step evalE evalArgs evalBin bind setLocs setLoc heap locals hd tl Nat.eqb]in Body
 end.
 match type of Body with
 |context[invoke p(exec p fuel)bName[add base(W 8)]?start]=>
  destruct(invoke p(exec p fuel)bName[add base(W 8)]start)as[[returned middle]|failure]eqn:CallB;cbn[bind]in Body;[|discriminate];
  destruct(AguaLNatPinsB.execution p fuel bName pinName(add base(W 8))start returned middle BLookup PinLookup CallB)
   as[Returned[Locals WritesB]];
  subst returned;destruct middle as[second secondLocals];cbn[heap locals]in Locals,WritesB;subst secondLocals;
  cbn[step evalE evalArgs evalBin bind setLocs setLoc heap locals hd tl Nat.eqb]in Body
 end.
 match type of Body with
 |context[invoke p(exec p fuel)cName[add base(W 15)]?start]=>
  destruct(invoke p(exec p fuel)cName[add base(W 15)]start)as[[returned middle]|failure]eqn:CallC;cbn[bind]in Body;[|discriminate];
  destruct(AguaLNatPinsC.execution p fuel cName pinName(add base(W 15))start returned middle CLookup PinLookup CallC)
   as[Returned[Locals WritesC]];
  subst returned;destruct middle as[third thirdLocals];cbn[heap locals]in Locals,WritesC;subst thirdLocals;
  cbn[step evalE evalArgs evalBin bind setLocs setLoc heap locals hd tl Nat.eqb]in Body
 end.
 injection Body as Signal Last;subst signal last final;cbn[retVal]in Values.
 exists base,first,second;split;[exact Values|split;[reflexivity|]].
 split;[exact Base|split;[exact Room|split;[exact NoWrap|]]].
 exact(conj Header(conj WritesA(conj WritesB WritesC))).
Qed.
End AguaLNatPins.
Print Assumptions AguaLNatPins.execution.
