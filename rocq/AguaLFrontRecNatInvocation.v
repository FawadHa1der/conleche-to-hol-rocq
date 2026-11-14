(** Complete actual numeric-list payload invocation, with an input-sized
    canonical result and caller-state preservation. Validation is separate. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontReadNatCode AguaLFrontRecNatCode AguaLFrontRecNatLoop.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontReadNatCode AguaLFrontRecNatCode AguaLFrontRecNatLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontRecNatInvocation.
Definition recNatInitial m origin:=setLoc(State m(localsInit[origin]))0(add origin(W 1)).
Definition recNatValue m origin:=match recNatFuel(5+2*List.length(bytes m 243))(recNatInitial m origin)with
 |Some(values,_)=>values|None=>[W 0;W 0;W 0]end.
Local Opaque word byte U W add recNatFuel recNatLoop.
Theorem rec_nat_complete p fuel name numName digitsName readName s origin:
 lookup p name=Some(exactRecNatList numName readName) ->
 lookup p numName=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 lookup p readName=Some exactReadNat ->(2*List.length(bytes(heap s)243)+4<fuel)%nat ->
 invoke p(exec p fuel)name[origin]s=Ok(recNatValue(heap s)origin,s).
Proof.
 intros Name Number Digits Read Enough;destruct fuel as[|fuel];[lia|].
 set(start:=recNatInitial(heap s)origin).
 destruct(rec_nat_loop_complete p(Datatypes.S fuel)numName digitsName readName start Number Digits Read
 ltac:(cbn[start recNatInitial setLoc heap];lia))as[values[t[Loop[Model Memory]]]].
 destruct(rec_nat_loop_complete p(5+2*List.length(bytes(heap s)243))numName digitsName readName start Number Digits Read
 ltac:(cbn[start recNatInitial setLoc heap];lia))as[canonical[last[CanonicalRun[CanonicalModel CanonicalMemory]]]].
 destruct(rec_nat_fuel_unique _ _ start values t canonical last Model CanonicalModel)as[Values Same].
 unfold recNatValue;fold start;rewrite CanonicalModel;subst canonical.
 unfold invoke;rewrite Name.
 change(bind(step p(exec p fuel)(recNatEntry numName readName)(State(heap s)(localsInit[origin])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(values,s)).
 unfold recNatEntry,recNatIncrement;cbn[step evalE evalBin bind locals localsInit nth];fold start.
 change(step p(exec p fuel)(recNatLoop numName readName)start=Ok(Returned values,t))in Loop.
 unfold start,recNatInitial in Loop;rewrite Loop;cbn[bind retVal];rewrite Memory;destruct s;reflexivity.
Qed.
Theorem rec_nat_finite p name numName digitsName readName s origin:
 lookup p name=Some(exactRecNatList numName readName) ->
 lookup p numName=Some(exactNumEnd digitsName) ->lookup p digitsName=Some(exactSkip decimalClasses) ->
 lookup p readName=Some exactReadNat ->
 invoke p(exec p(5+2*List.length(bytes(heap s)243)))name[origin]s=Ok(recNatValue(heap s)origin,s).
Proof. intros;apply(rec_nat_complete p _ name numName digitsName readName);try assumption;lia. Qed.
End AguaLFrontRecNatInvocation.
Print Assumptions AguaLFrontRecNatInvocation.rec_nat_finite.
