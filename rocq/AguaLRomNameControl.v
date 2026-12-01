(** Literal branching and recursive-call boundaries for the original ROM
    name decoder. Each successful call retains the actual intermediate state. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
 AguaLRomNameCode AguaLRomNameBranches AguaLRomNameStringExecution.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
 AguaLRomNameCode AguaLRomNameBranches AguaLRomNameStringExecution.
Unset Implicit Arguments.
Module AguaLRomNameControl.
Local Opaque U W add evalBin invoke romNameAnon romNameString romNameNumber romNameDispatch romNameParent.
Theorem rom_name_tail_nonzero p fuel self anon wordReader put stringIntern numberIntern s signal final:
 eqb(locals s 1)(W 0)=false->
 step p(exec p fuel)(romNameTail self anon wordReader put stringIntern numberIntern)s=Ok(signal,final)->
 step p(exec p fuel)(romNameParent self wordReader put stringIntern numberIntern)s=Ok(signal,final).
Proof.
 intros Nonzero Run;cbn[romNameTail step evalC evalE evalCmp bind]in Run;rewrite Nonzero in Run;exact Run.
Qed.
Theorem rom_name_tail_zero p fuel self anon wordReader put stringIntern numberIntern s signal final:
 eqb(locals s 1)(W 0)=true->
 step p(exec p fuel)(romNameTail self anon wordReader put stringIntern numberIntern)s=Ok(signal,final)->
 step p(exec p fuel)(romNameAnon anon)s=Ok(signal,final).
Proof.
 intros Zero Run;cbn[romNameTail step evalC evalE evalCmp bind]in Run;rewrite Zero in Run.
 destruct(step p(exec p fuel)(romNameAnon anon)s)as[[out after]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
 destruct(rom_name_anon_step p fuel anon s out after Call)as[returned[callee[_[Signal Rest]]]].
 subst out;injection Run as Signal Final;subst signal final;reflexivity.
Qed.
Theorem rom_name_parent_step p fuel self wordReader put stringIntern numberIntern s signal final:
 step p(exec p fuel)(romNameParent self wordReader put stringIntern numberIntern)s=Ok(signal,final)->
 exists childValues childAfter wordValues wordAfter,
 invoke p(exec p fuel)self[add(locals s 0)(W 1)]s=Ok(childValues,childAfter)/\
 invoke p(exec p fuel)wordReader[locals(setLocs childAfter[2%nat;3%nat]childValues)3]
   (setLocs childAfter[2%nat;3%nat]childValues)=Ok(wordValues,wordAfter)/\
 step p(exec p fuel)(romNameDispatch put stringIntern numberIntern)
   (setLocs wordAfter[4%nat]wordValues)=Ok(signal,final).
Proof.
 intro Run;cbn[romNameParent step evalArgs evalE bind]in Run.
 change(evalBin BAdd(locals s 0)(W 1))with(add(locals s 0)(W 1))in Run.
 destruct(invoke p(exec p fuel)self[add(locals s 0)(W 1)]s)as[[childValues childAfter]|error]eqn:Child;
 cbn[bind]in Run;[|discriminate].
 destruct(invoke p(exec p fuel)wordReader[locals(setLocs childAfter[2%nat;3%nat]childValues)3]
 (setLocs childAfter[2%nat;3%nat]childValues))as[[wordValues wordAfter]|error]eqn:Word;
 cbn[bind]in Run;[|discriminate].
 exists childValues,childAfter,wordValues,wordAfter;split;[reflexivity|split;[exact Word|exact Run]].
Qed.
Theorem rom_name_dispatch_string p fuel put stringIntern numberIntern s signal final:
 eqb(locals s 1)(W 1)=true->
 step p(exec p fuel)(romNameDispatch put stringIntern numberIntern)s=Ok(signal,final)->
 step p(exec p fuel)(romNameString put stringIntern)s=Ok(signal,final).
Proof.
 intros String Run;cbn[romNameDispatch step evalC evalE evalCmp bind]in Run;rewrite String in Run.
 destruct(step p(exec p fuel)(romNameString put stringIntern)s)as[[out after]|error]eqn:Call;
 cbn[bind]in Run;[|discriminate].
 destruct(rom_name_string_return p fuel put stringIntern s out after Call)as[values Signal].
 subst out;injection Run as Signal Final;subst signal final;reflexivity.
Qed.
Theorem rom_name_dispatch_number p fuel put stringIntern numberIntern s signal final:
 eqb(locals s 1)(W 1)=false->eqb(locals s 1)(W 2)=true->
 step p(exec p fuel)(romNameDispatch put stringIntern numberIntern)s=Ok(signal,final)->
 step p(exec p fuel)(romNameNumber numberIntern)s=Ok(signal,final).
Proof.
 intros NotString Number Run;cbn[romNameDispatch step evalC evalE evalCmp bind]in Run;
 rewrite NotString in Run;cbn[bind step evalC evalE evalCmp]in Run;rewrite Number in Run;exact Run.
Qed.
Theorem rom_name_dispatch_tag p fuel put stringIntern numberIntern s signal final:
 eqb(locals s 1)(W 1)=false->
 step p(exec p fuel)(romNameDispatch put stringIntern numberIntern)s=Ok(signal,final)->
 eqb(locals s 1)(W 2)=true.
Proof.
 intros NotString Run;cbn[romNameDispatch step evalC evalE evalCmp bind]in Run;rewrite NotString in Run;cbn[bind step evalC evalE evalCmp]in Run.
 destruct(eqb(locals s 1)(W 2))eqn:Number;[reflexivity|discriminate].
Qed.
End AguaLRomNameControl.
Print Assumptions AguaLRomNameControl.rom_name_parent_step.
Print Assumptions AguaLRomNameControl.rom_name_dispatch_tag.
