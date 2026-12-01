(** The string-name branch copies its component before passing the actual
    pool handle to the interner, then checks its returned handle and cursor. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLRomNameCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLRomNameCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLRomNameStringExecution.
Local Opaque U W add evalBin invoke setLocs romNameStringDone.
Theorem rom_name_string_calls p fuel put stringIntern s signal final:
 step p(exec p fuel)(romNameString put stringIntern)s=Ok(signal,final)->
 exists putValues written returned after,
 invoke p(exec p fuel)put[add(locals s 3)(W 8);locals s 4]s=Ok(putValues,written)/\
 invoke p(exec p fuel)stringIntern
 [locals(setLocs written[5%nat]putValues)2;locals(setLocs written[5%nat]putValues)5;locals(setLocs written[5%nat]putValues)4]
 (setLocs written[5%nat]putValues)=Ok(returned,after)/\
 step p(exec p fuel)romNameStringDone(setLocs after[2%nat]returned)=Ok(signal,final).
Proof.
 intro Run;cbn[romNameString step evalE evalArgs bind]in Run.
 change(evalBin BAdd(locals s 3)(W 8))with(add(locals s 3)(W 8))in Run.
 destruct(invoke p(exec p fuel)put[add(locals s 3)(W 8);locals s 4]s)as[[putValues written]|error]eqn:Put;
 cbn[bind]in Run;[|discriminate].
 destruct(invoke p(exec p fuel)stringIntern
 [locals(setLocs written[5%nat]putValues)2;locals(setLocs written[5%nat]putValues)5;locals(setLocs written[5%nat]putValues)4]
 (setLocs written[5%nat]putValues))as[[returned after]|error]eqn:Intern;
 cbn[bind]in Run;[|discriminate].
 exists putValues,written,returned,after;split;[reflexivity|split;[exact Intern|exact Run]].
Qed.
Theorem rom_name_string_done p fuel s signal final:
 step p(exec p fuel)romNameStringDone s=Ok(signal,final)->
 U(locals s 2)<4294967296/\
 signal=Returned[locals s 2;add(add(locals s 3)(W 8))(locals s 4)]/\final=s.
Proof.
 intro Run;cbn[romNameStringDone romNameBound step evalC evalCmp evalE evalArgs bind]in Run.
 match type of Run with context[if ?guard then _ else _]=>destruct guard eqn:Bound end;
 cbn[bind]in Run;[discriminate|].
 apply Z.leb_gt in Bound;change(U(locals s 2)<4294967296)in Bound.
 change(evalBin BAdd(evalBin BAdd(locals s 3)(W 8))(locals s 4))
 with(add(add(locals s 3)(W 8))(locals s 4))in Run.
 injection Run as Signal Final;split;[exact Bound|split;[symmetry;exact Signal|symmetry;exact Final]].
Qed.
Theorem rom_name_string_return p fuel put stringIntern s signal final:
 step p(exec p fuel)(romNameString put stringIntern)s=Ok(signal,final)->exists values,signal=Returned values.
Proof.
 intro Run;destruct(rom_name_string_calls p fuel put stringIntern s signal final Run)
 as[putValues[written[returned[after[_[_ Finish]]]]]].
 destruct(rom_name_string_done p fuel(setLocs after[2%nat]returned)signal final Finish)as[_[Signal _]].
 eexists;exact Signal.
Qed.
End AguaLRomNameStringExecution.
Print Assumptions AguaLRomNameStringExecution.rom_name_string_calls.
Print Assumptions AguaLRomNameStringExecution.rom_name_string_done.
