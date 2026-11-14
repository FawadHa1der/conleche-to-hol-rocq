(** Actual string-field dispatch through the validating scan_string.
    Helper contracts are the previously proved actual invocation contracts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontUnescapeContracts
 AguaLFrontScanStringCode AguaLFrontScanStringContracts AguaLFrontScanStringExecution AguaLFrontSubValCode.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontUnescapeContracts
 AguaLFrontScanStringCode AguaLFrontScanStringContracts AguaLFrontScanStringExecution AguaLFrontSubValCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubValString.
Local Opaque word byte U W eqb.
Theorem sub_val_string_body p fuel binderName boolName listName stringName slotName
 closeClasses hasClasses validClasses closeName hasName unescapeName validName s q t :
 lookup p stringName=Some(exactScanString closeName hasName unescapeName validName) ->
 StrCloseContract p closeClasses closeName -> HasEscapeContract p hasClasses hasName ->
 UnescapeContract p validClasses unescapeName -> Utf8ValidContract p validClasses validName ->
 locals s 1%nat=W 56 ->
 step p(exec p fuel)(subValBody binderName boolName listName stringName slotName)s=Ok(q,t) ->
 exists endpoint,q=Returned[endpoint] /\ heap t=heap s /\
 scanStringModel fuel(heap s)closeClasses hasClasses validClasses(locals s 2%nat)=Some endpoint.
Proof.
 intros String Close Has Unescape Valid Key Run;unfold subValBody in Run;
 cbn[step evalC evalE evalCmp bind]in Run;rewrite Key in Run.
 assert(A:eqb(W 56)(W 5)=false)by reflexivity.
 assert(B:eqb(W 56)(W 37)=false)by reflexivity.
 assert(C:eqb(W 56)(W 64)=false)by reflexivity.
 rewrite A in Run;cbn[step evalC evalE evalCmp bind]in Run;rewrite Key,B in Run.
 cbn[step evalC evalE evalCmp bind]in Run;rewrite Key,C in Run.
 cbn[step evalC evalE evalCmp bind]in Run;rewrite Key,eqb_refl in Run.
 cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)stringName[locals s 2%nat]s)as[[values after]|error]eqn:Call;
 cbn[bind]in Run;[|discriminate].
 destruct(scan_string_invoke p fuel stringName closeClasses hasClasses validClasses closeName hasName unescapeName validName
 s(locals s 2%nat)values after String Close Has Unescape Valid Call)as[endpoint[Values[Same Model]]].
 subst values after;cbn[step evalArgs evalE bind setLocs setLoc locals Nat.eqb hd tl]in Run.
 inversion Run;subst;exists endpoint;repeat split;auto.
Qed.
Theorem sub_val_string_invoke p fuel name binderName boolName listName stringName slotName
 closeClasses hasClasses validClasses closeName hasName unescapeName validName s position value values final :
 lookup p name=Some(exactSubVal binderName boolName listName stringName slotName) ->
 lookup p stringName=Some(exactScanString closeName hasName unescapeName validName) ->
 StrCloseContract p closeClasses closeName -> HasEscapeContract p hasClasses hasName ->
 UnescapeContract p validClasses unescapeName -> Utf8ValidContract p validClasses validName ->
 invoke p(exec p fuel)name[position;W 56;value]s=Ok(values,final) ->
 exists endpoint,values=[endpoint] /\ final=s /\
 scanStringModel (Nat.pred fuel)(heap s)closeClasses hasClasses validClasses value=Some endpoint.
Proof.
 intros Lookup String Close Has Unescape Valid Run;
 apply invoke_body with(fd:=exactSubVal binderName boolName listName stringName slotName)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel;[discriminate|].
 change(step p(exec p fuel)(subValBody binderName boolName listName stringName slotName)
 (State(heap s)(localsInit[position;W 56;value]))=Ok(signal,last))in Body.
 destruct(sub_val_string_body p fuel binderName boolName listName stringName slotName
 closeClasses hasClasses validClasses closeName hasName unescapeName validName
 (State(heap s)(localsInit[position;W 56;value]))signal last String Close Has Unescape Valid eq_refl Body)
 as[endpoint[Signal[Memory Model]]].
 subst signal;cbn[retVal]in Values;subst values final;exists endpoint;split;[reflexivity|split;[|exact Model]].
 rewrite Memory;destruct s;reflexivity.
Qed.
End AguaLFrontSubValString.
Print Assumptions AguaLFrontSubValString.sub_val_string_invoke.
