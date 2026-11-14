(** Complete actual scan_string invocation. The input guard, checked
    quote read, all validating helper calls and return paths are covered. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLFrontEscapeSur AguaLFrontUtf8CharModel
  AguaLFrontUnescapeContracts AguaLFrontScanStringCode AguaLFrontScanStringContracts AguaLFrontScanStringQuote.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLFrontEscapeSur AguaLFrontUtf8CharModel
  AguaLFrontUnescapeContracts AguaLFrontScanStringCode AguaLFrontScanStringContracts AguaLFrontScanStringQuote.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontScanStringExecution.
Local Opaque word byte U W B UB add eqb scanStringQuote scanStringQuoteModel.
Theorem scan_string_body p fuel closeClasses hasClasses validClasses closeName hasName unescapeName validName s signal final :
  StrCloseContract p closeClasses closeName -> HasEscapeContract p hasClasses hasName ->
  UnescapeContract p validClasses unescapeName -> Utf8ValidContract p validClasses validName ->
  step p(exec p fuel)(scanStringBody closeName hasName unescapeName validName)s=Ok(signal,final) ->
  exists value,signal=Returned[value] /\ heap final=heap s /\
    scanStringBodyModel fuel(heap s)closeClasses hasClasses validClasses(locals s 0)=Some value.
Proof.
  intros Close Has Unescape Valid Run;unfold scanStringBody in Run;escape_reduce Run;unfold scanStringBodyModel.
  destruct(U(locals s 0)<?U(len8(heap s)243));escape_reduce Run.
  - unfold ld8,mapResult,checked in Run.
    destruct(getZ(bytes(heap s)243)(U(locals s 0)))as[c|]eqn:Read;cbn[bind]in Run;[|discriminate].
    escape_reduce Run;unfold utf8InputByte,getD;rewrite Read;cbn[andb].
    destruct(eqb(W(UB c))(W 34));escape_reduce Run.
    + destruct(step p(exec p fuel)(scanStringQuote closeName hasName unescapeName validName)s)as[[r after]|error]eqn:Quote;
        cbn[bind]in Run;[|discriminate].
      destruct(scan_string_quote p fuel closeClasses hasClasses validClasses closeName hasName unescapeName validName s r after
        Close Has Unescape Valid Quote)as[value[Signal[Memory Model]]].
      subst r;cbn[bind]in Run;injection Run as Signal State;subst signal final;exists value;auto.
    + injection Run as Signal State;subst signal final;exists(W 0);repeat split;reflexivity.
  - injection Run as Signal State;subst signal final;exists(W 0);repeat split;reflexivity.
Qed.
Theorem scan_string_invoke p fuel name closeClasses hasClasses validClasses closeName hasName unescapeName validName
  state index values final :
  lookup p name=Some(exactScanString closeName hasName unescapeName validName) ->
  StrCloseContract p closeClasses closeName -> HasEscapeContract p hasClasses hasName ->
  UnescapeContract p validClasses unescapeName -> Utf8ValidContract p validClasses validName ->
  invoke p(exec p fuel)name[index]state=Ok(values,final) ->
  exists value,values=[value] /\ final=state /\
    scanStringModel fuel(heap state)closeClasses hasClasses validClasses index=Some value.
Proof.
  intros Name Close Has Unescape Valid Run;apply invoke_body with(fd:=exactScanString closeName hasName unescapeName validName)in Run;[|exact Name].
  destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
  change(step p(exec p fuel)(scanStringBody closeName hasName unescapeName validName)(State(heap state)(localsInit[index]))=Ok(signal,last))in Body.
  destruct(scan_string_body p fuel closeClasses hasClasses validClasses closeName hasName unescapeName validName
    (State(heap state)(localsInit[index]))signal last Close Has Unescape Valid Body)as[value[Signal[Memory Model]]].
  subst signal;cbn[retVal]in Values;subst values final;exists value;split;[reflexivity|split;[|exact Model]].
  rewrite Memory;destruct state;reflexivity.
Qed.
Print Assumptions scan_string_invoke.
End AguaLFrontScanStringExecution.
