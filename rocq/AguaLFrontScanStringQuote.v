(** The quoted branch executes the actual close/escape/UTF8 calls and
    returns precisely their finite word-model result, preserving the heap. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontEscapeSur
  AguaLFrontStrCloseCode AguaLFrontHasEscapeCode AguaLFrontUtf8ValidCode AguaLFrontUnescapeCode
  AguaLFrontUnescapeContracts AguaLFrontScanStringCode AguaLFrontScanStringContracts.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontEscapeSur
  AguaLFrontStrCloseCode AguaLFrontHasEscapeCode AguaLFrontUtf8ValidCode AguaLFrontUnescapeCode
  AguaLFrontUnescapeContracts AguaLFrontScanStringCode AguaLFrontScanStringContracts.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontScanStringQuote.
Local Opaque word byte U W add eqb strCloseModel hasEscapeValue utf8ValidModel unescapeModel.
Ltac scan_checked_call Run Contract:=
  multimatch type of Run with context[invoke ?p(exec ?p ?fuel)?name[?index;?ending]?state]=>
    let Call:=fresh "Validate"in let vs:=fresh "vs"in let after:=fresh "after"in let error:=fresh "error"in
    destruct(invoke p(exec p fuel)name[index;ending]state)as[[vs after]|error]eqn:Call;
    cbn[bind]in Run;[|discriminate];
    let value:=fresh "value"in let Values:=fresh "Values"in let Same:=fresh "Same"in let Model:=fresh "Model"in
    destruct(Contract fuel state index ending vs after Call)as[value[Values[Same Model]]];
    subst vs after;cbn[heap setLoc locals Nat.eqb]in Model;rewrite Model;escape_reduce Run
  end.
Theorem scan_string_quote p fuel closeClasses hasClasses validClasses closeName hasName unescapeName validName s signal final :
  StrCloseContract p closeClasses closeName -> HasEscapeContract p hasClasses hasName ->
  UnescapeContract p validClasses unescapeName -> Utf8ValidContract p validClasses validName ->
  step p(exec p fuel)(scanStringQuote closeName hasName unescapeName validName)s=Ok(signal,final) ->
  exists value,signal=Returned[value] /\ heap final=heap s /\
    scanStringQuoteModel fuel(heap s)closeClasses hasClasses validClasses(locals s 0)=Some value.
Proof.
  intros Close Has Unescape Valid Run;unfold scanStringQuote,scanStringStart in Run;escape_reduce Run.
  destruct(invoke p(exec p fuel)closeName[add(locals s 0)(W 1)]s)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
  destruct(Close fuel s(add(locals s 0)(W 1))values after Call)as[ending[Values[Same Model]]];subst values after.
  unfold scanStringQuoteModel;rewrite Model;escape_reduce Run.
  destruct(eqb ending(W 0));escape_reduce Run.
  - injection Run as Signal State;subst signal final;exists(W 0);repeat split;reflexivity.
  - destruct(invoke p(exec p fuel)hasName[add(locals s 0)(W 1);ending](setLoc s 1 ending))as[[values after]|error]eqn:Check;
      cbn[bind]in Run;[|discriminate].
    destruct(Has fuel(setLoc s 1 ending)(add(locals s 0)(W 1))ending values after Check)as[Values Same];subst values after;escape_reduce Run.
    destruct(eqb(hasEscapeValue(heap s)hasClasses(add(locals s 0)(W 1))ending)(W 0));escape_reduce Run.
    + scan_checked_call Run Valid;destruct(eqb value(W 0));escape_reduce Run;
        injection Run as Signal State;subst signal final;eexists;repeat split;reflexivity.
    + scan_checked_call Run Unescape;destruct(eqb value(W 0));escape_reduce Run;
        injection Run as Signal State;subst signal final;eexists;repeat split;reflexivity.
Qed.
Print Assumptions scan_string_quote.
End AguaLFrontScanStringQuote.
