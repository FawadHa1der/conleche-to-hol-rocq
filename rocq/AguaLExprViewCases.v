(** The ten actual return branches preserve memory and return the literal
    decoded tag. For forall and sort, the returned payload is the physical
    record used by telescope validation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPackKey AguaLArenaPairFields
 AguaLFrontIdGet AguaLExprViewCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPackKey AguaLArenaPairFields
 AguaLFrontIdGet AguaLExprViewCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLExprViewCases.
Local Opaque U W evalBin eqb ld64.
Lemma half_low v:half32b false v=keyLow v.
Proof. change(evalBin BAnd v(W 4294967295)=keyLow v);apply key_low_instruction. Qed.
Lemma half_high v:half32b true v=keyHigh v.
Proof. change(evalBin BShr v(W 32)=keyHigh v);apply key_high_instruction. Qed.
Local Opaque half32b.
Theorem expr_view_cases p k s signal final:
 step p k exprViewCases s=Ok(signal,final)->
 heap final=heap s/\exists a b c,signal=Returned[locals s 1;a;b;c]/\
 (locals s 1=W 6->a=keyLow(readWord(heap s)(tierA 29(locals s 2))(locals s 3))/\
                      b=keyHigh(readWord(heap s)(tierA 29(locals s 2))(locals s 3)))/\
 (locals s 1=W 2->a=readWord(heap s)(tierA 16(locals s 2))(locals s 3)).
Proof.
 intro Run;unfold exprViewCases,exprViewCase,exprViewWide,exprViewCheck in Run.
 cbn[step evalC evalCmp evalE evalArgs bind]in Run.
 repeat match type of Run with
 |context[if ?test then _ else _]=>
   let Test:=fresh "Test" in destruct test eqn:Test;cbn[bind heap locals setLoc Nat.eqb]in Run;try discriminate
 |context[ld64 ?memory ?array ?index]=>
   let Read:=fresh "Read" in destruct(ld64 memory array index)eqn:Read;cbn[bind heap locals setLoc Nat.eqb]in Run;try discriminate
 end.
 all:injection Run as Signal State;subst signal final;split;[reflexivity|].
 all:match goal with H:eqb(locals ?state 1)?tag=true|-_=>apply eqb_spec in H;rewrite H end.
 all:eexists;eexists;eexists;split;[reflexivity|];split;intro Same;try discriminate.
 all:repeat match goal with H:ld64 ?m ?a ?i=Ok ?v|-_=>
   let E:=fresh "Value" in pose proof(front_id_ld64 m a i v H)as E;clear H;rewrite E end.
 all:rewrite ?half_low,?half_high;auto.
Qed.
End AguaLExprViewCases.
Print Assumptions AguaLExprViewCases.expr_view_cases.
