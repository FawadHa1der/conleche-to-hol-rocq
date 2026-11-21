(** Exact original string-code execution, deriving escape and ROM matcher
    results from their real calls and retaining every rejection code. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontDeclStringCode
 AguaLFrontHasEscapeCode AguaLFrontHasEscapeExecution AguaLFrontMatchCode AguaLFrontMatchTotal.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontDeclStringCode
 AguaLFrontHasEscapeCode AguaLFrontHasEscapeExecution AguaLFrontMatchCode AguaLFrontMatchTotal.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclStringExecution.
Local Opaque word byte U W eqb len8 add sub hasEscapeValue matchValue invoke exec.
Ltac string_code_simpl Run:=cbn[bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth setLocs setLoc Nat.eqb hd tl retVal]in Run.
Theorem decl_string_code_invoke p fuel name classes table s index ending key values final:
 lookup p name=Some exactDeclStringCode->lookup p "has_escape"=Some(exactHasEscape classes)->
 lookup p "match_dlit"=Some(exactMatch table)->
 invoke p(exec p(Datatypes.S fuel))name[index;ending;key]s=Ok(values,final)->
 values=[declStringCodeValue(heap s)classes table index ending key]/\final=s.
Proof.
 intros Lookup Has Match Run;unfold invoke at 1 in Run;rewrite Lookup in Run.
 cbn[exactDeclStringCode body exec declStringCodeBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run.
 string_code_simpl Run;unfold declStringCodeValue.
 repeat multimatch type of Run with
 |context[if ?test then _ else _]=>destruct test eqn:?;string_code_simpl Run
 |context[invoke ?program(exec ?program ?remaining)"has_escape" [?start;?last] ?ready]=>
   let Call:=fresh "HasCall"in let vs:=fresh "vs"in let after:=fresh "after"in let error:=fresh "error"in
   destruct(invoke program(exec program remaining)"has_escape"[start;last]ready)as[[vs after]|error]eqn:Call;
   cbn[bind]in Run;[|discriminate];
   destruct(has_escape_invoke program remaining classes "has_escape"ready start last vs after Has Call)as[Values Final];
   subst vs after;clear Call;string_code_simpl Run
 |context[invoke ?program(exec ?program ?remaining)"match_dlit" [?start;?offset;?count] ?ready]=>
   let Call:=fresh "MatchCall"in let vs:=fresh "vs"in let after:=fresh "after"in let error:=fresh "error"in
   destruct(invoke program(exec program remaining)"match_dlit"[start;offset;count]ready)as[[vs after]|error]eqn:Call;
   cbn[bind]in Run;[|discriminate];
   destruct(match_result program remaining "match_dlit"table ready start offset count vs after Match Call)as[Values Final];
   subst vs after;clear Call;string_code_simpl Run
 end.
 all:try discriminate.
 all:destruct s;injection Run as Values Final;subst;split;reflexivity.
Qed.
End AguaLFrontDeclStringExecution.
Print Assumptions AguaLFrontDeclStringExecution.decl_string_code_invoke.
