(** Actual seven reserved-name reads and checked workspace stores used by
    nat_op_pins_b. Successful execution derives every store guard. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLPinAt AguaLPinVectorWrites.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLPinAt AguaLPinVectorWrites.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNatPinsB.
Definition pinBlockBody pinName:=Seq(Call[1%nat]pinName[Const(W 22)])(Seq(Call[2%nat]pinName[Const(W 23)])(Seq(Call[3%nat]pinName[Const(W 24)])(Seq(Call[4%nat]pinName[Const(W 25)])(Seq(Call[5%nat]pinName[Const(W 26)])(Seq(Call[6%nat]pinName[Const(W 27)])(Seq(Call[7%nat]pinName[Const(W 28)])(Seq(St64 200(Var 0)(Var 1))(Seq(St64 200(Binary BAdd(Var 0)(Const(W 1)))(Var 2))(Seq(St64 200(Binary BAdd(Var 0)(Const(W 2)))(Var 3))(Seq(St64 200(Binary BAdd(Var 0)(Const(W 3)))(Var 4))(Seq(St64 200(Binary BAdd(Var 0)(Const(W 4)))(Var 5))(Seq(St64 200(Binary BAdd(Var 0)(Const(W 5)))(Var 6))(Seq(St64 200(Binary BAdd(Var 0)(Const(W 6)))(Var 7))(Return[Const(W 0)])))))))))))))).
Definition exactPinBlock pinName:=FunDecl 1 8(pinBlockBody pinName).
Definition pinValues m:list word:=[readWord m(tier0 128)(add(W 1)(W 22));readWord m(tier0 128)(add(W 1)(W 23));readWord m(tier0 128)(add(W 1)(W 24));readWord m(tier0 128)(add(W 1)(W 25));readWord m(tier0 128)(add(W 1)(W 26));readWord m(tier0 128)(add(W 1)(W 27));readWord m(tier0 128)(add(W 1)(W 28))].
Local Opaque U W add eqb readWord set64 bound invoke exec.
Theorem execution p fuel selfName pinName base s values final:
 lookup p selfName=Some(exactPinBlock pinName)->lookup p pinName=Some exactPinAt->
 invoke p(exec p fuel)selfName[base]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\Writes base 0(pinValues(heap s))(heap s)(heap final).
Proof.
 intros Lookup PinLookup Run;destruct(@invoke_body p(exec p fuel)selfName(exactPinBlock pinName)[base]s values final Lookup Run)
 as[signal[last[Body[Values Final]]]].
 destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(pinBlockBody pinName)(State(heap s)(localsInit[base]))=Ok(signal,last))in Body.
 cbn[pinBlockBody step evalE evalArgs evalBin bind heap locals localsInit nth]in Body.
 match type of Body with
 |context[invoke p(exec p fuel)pinName[W 22]?start]=>
  let ValuesNow:=fresh "ValuesNow" in let StateNow:=fresh "StateNow" in
  let returned:=fresh "returned" in let middle:=fresh "middle" in let failure:=fresh "failure" in let Call:=fresh "Call" in
  destruct(invoke p(exec p fuel)pinName[W 22]start)as[[returned middle]|failure]eqn:Call;cbn[bind]in Body;[|discriminate];
  destruct(AguaLPinAt.execution p fuel pinName(W 22)start returned middle PinLookup Call)as[ValuesNow[StateNow _]];
  subst returned middle;cbn[step evalE evalArgs evalBin bind setLocs setLoc heap locals hd tl Nat.eqb]in Body
 end.
 match type of Body with
 |context[invoke p(exec p fuel)pinName[W 23]?start]=>
  let ValuesNow:=fresh "ValuesNow" in let StateNow:=fresh "StateNow" in
  let returned:=fresh "returned" in let middle:=fresh "middle" in let failure:=fresh "failure" in let Call:=fresh "Call" in
  destruct(invoke p(exec p fuel)pinName[W 23]start)as[[returned middle]|failure]eqn:Call;cbn[bind]in Body;[|discriminate];
  destruct(AguaLPinAt.execution p fuel pinName(W 23)start returned middle PinLookup Call)as[ValuesNow[StateNow _]];
  subst returned middle;cbn[step evalE evalArgs evalBin bind setLocs setLoc heap locals hd tl Nat.eqb]in Body
 end.
 match type of Body with
 |context[invoke p(exec p fuel)pinName[W 24]?start]=>
  let ValuesNow:=fresh "ValuesNow" in let StateNow:=fresh "StateNow" in
  let returned:=fresh "returned" in let middle:=fresh "middle" in let failure:=fresh "failure" in let Call:=fresh "Call" in
  destruct(invoke p(exec p fuel)pinName[W 24]start)as[[returned middle]|failure]eqn:Call;cbn[bind]in Body;[|discriminate];
  destruct(AguaLPinAt.execution p fuel pinName(W 24)start returned middle PinLookup Call)as[ValuesNow[StateNow _]];
  subst returned middle;cbn[step evalE evalArgs evalBin bind setLocs setLoc heap locals hd tl Nat.eqb]in Body
 end.
 match type of Body with
 |context[invoke p(exec p fuel)pinName[W 25]?start]=>
  let ValuesNow:=fresh "ValuesNow" in let StateNow:=fresh "StateNow" in
  let returned:=fresh "returned" in let middle:=fresh "middle" in let failure:=fresh "failure" in let Call:=fresh "Call" in
  destruct(invoke p(exec p fuel)pinName[W 25]start)as[[returned middle]|failure]eqn:Call;cbn[bind]in Body;[|discriminate];
  destruct(AguaLPinAt.execution p fuel pinName(W 25)start returned middle PinLookup Call)as[ValuesNow[StateNow _]];
  subst returned middle;cbn[step evalE evalArgs evalBin bind setLocs setLoc heap locals hd tl Nat.eqb]in Body
 end.
 match type of Body with
 |context[invoke p(exec p fuel)pinName[W 26]?start]=>
  let ValuesNow:=fresh "ValuesNow" in let StateNow:=fresh "StateNow" in
  let returned:=fresh "returned" in let middle:=fresh "middle" in let failure:=fresh "failure" in let Call:=fresh "Call" in
  destruct(invoke p(exec p fuel)pinName[W 26]start)as[[returned middle]|failure]eqn:Call;cbn[bind]in Body;[|discriminate];
  destruct(AguaLPinAt.execution p fuel pinName(W 26)start returned middle PinLookup Call)as[ValuesNow[StateNow _]];
  subst returned middle;cbn[step evalE evalArgs evalBin bind setLocs setLoc heap locals hd tl Nat.eqb]in Body
 end.
 match type of Body with
 |context[invoke p(exec p fuel)pinName[W 27]?start]=>
  let ValuesNow:=fresh "ValuesNow" in let StateNow:=fresh "StateNow" in
  let returned:=fresh "returned" in let middle:=fresh "middle" in let failure:=fresh "failure" in let Call:=fresh "Call" in
  destruct(invoke p(exec p fuel)pinName[W 27]start)as[[returned middle]|failure]eqn:Call;cbn[bind]in Body;[|discriminate];
  destruct(AguaLPinAt.execution p fuel pinName(W 27)start returned middle PinLookup Call)as[ValuesNow[StateNow _]];
  subst returned middle;cbn[step evalE evalArgs evalBin bind setLocs setLoc heap locals hd tl Nat.eqb]in Body
 end.
 match type of Body with
 |context[invoke p(exec p fuel)pinName[W 28]?start]=>
  let ValuesNow:=fresh "ValuesNow" in let StateNow:=fresh "StateNow" in
  let returned:=fresh "returned" in let middle:=fresh "middle" in let failure:=fresh "failure" in let Call:=fresh "Call" in
  destruct(invoke p(exec p fuel)pinName[W 28]start)as[[returned middle]|failure]eqn:Call;cbn[bind]in Body;[|discriminate];
  destruct(AguaLPinAt.execution p fuel pinName(W 28)start returned middle PinLookup Call)as[ValuesNow[StateNow _]];
  subst returned middle;cbn[step evalE evalArgs evalBin bind setLocs setLoc heap locals hd tl Nat.eqb]in Body
 end.
 repeat match type of Body with
 |context[if bound ?index ?storage then _ else _]=>
  let Room:=fresh "Room" in destruct(bound index storage)eqn:Room;
  cbn[step evalE evalArgs evalBin bind setHeap heap locals setLoc Nat.eqb]in Body;[|discriminate]
 end.
 injection Body as Signal Last;subst signal last final;cbn[retVal]in Values.
 split;[exact Values|split;[reflexivity|]].
 cbn[pinValues heap];repeat(eapply put;[cbn[address];eassumption|]);apply done.
Qed.
End AguaLNatPinsB.
Print Assumptions AguaLNatPinsB.execution.
