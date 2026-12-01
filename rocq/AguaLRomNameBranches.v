(** Checked original branch executions expose their real interning calls,
    exact returned cursor and enforced 32-bit result-handle bound. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLRomNameCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLRomNameCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLRomNameBranches.
Local Opaque U W add evalBin invoke.
Theorem rom_name_anon_step p fuel anon s signal final:
 step p(exec p fuel)(romNameAnon anon)s=Ok(signal,final)->
 exists returned after,
 invoke p(exec p fuel)anon[]s=Ok(returned,after)/\
 signal=Returned[hd(W 0)returned;add(locals s 0)(W 1)]/\
 U(hd(W 0)returned)<4294967296/\final=setLocs after[2%nat]returned.
Proof.
 intro Run;cbn[romNameAnon romNameBound step evalArgs evalE evalC evalCmp bind]in Run.
 destruct(invoke p(exec p fuel)anon[]s)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 cbn[step evalC evalCmp evalE evalArgs bind setLocs setLoc locals Nat.eqb hd tl]in Run.
 match type of Run with context[if ?guard then _ else _]=>destruct guard eqn:Bound end;
 cbn[bind step evalE evalArgs]in Run;[discriminate|].
 apply Z.leb_gt in Bound;change(U(hd(W 0)returned)<4294967296)in Bound.
 cbn[setLoc locals Nat.eqb]in Run;rewrite Locals in Run.
 change(evalBin BAdd(locals s 0)(W 1))with(add(locals s 0)(W 1))in Run.
 injection Run as Signal Final;exists returned,after;split;[reflexivity|split;[symmetry;exact Signal|split;[exact Bound|symmetry;exact Final]]].
Qed.
Theorem rom_name_number_step p fuel numberIntern s signal final:
 step p(exec p fuel)(romNameNumber numberIntern)s=Ok(signal,final)->
 exists returned after,
 invoke p(exec p fuel)numberIntern[locals s 2;locals s 4]s=Ok(returned,after)/\
 signal=Returned[hd(W 0)returned;add(locals s 3)(W 8)]/\
 U(hd(W 0)returned)<4294967296/\final=setLocs after[2%nat]returned.
Proof.
 intro Run;cbn[romNameNumber romNameBound step evalArgs evalE evalC evalCmp bind]in Run.
 destruct(invoke p(exec p fuel)numberIntern[locals s 2;locals s 4]s)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 cbn[step evalC evalCmp evalE evalArgs bind setLocs setLoc locals Nat.eqb hd tl]in Run.
 match type of Run with context[if ?guard then _ else _]=>destruct guard eqn:Bound end;
 cbn[bind step evalE evalArgs]in Run;[discriminate|].
 apply Z.leb_gt in Bound;change(U(hd(W 0)returned)<4294967296)in Bound.
 cbn[setLoc locals Nat.eqb]in Run;rewrite Locals in Run.
 change(evalBin BAdd(locals s 3)(W 8))with(add(locals s 3)(W 8))in Run.
 injection Run as Signal Final;exists returned,after;split;[reflexivity|split;[symmetry;exact Signal|split;[exact Bound|symmetry;exact Final]]].
Qed.
End AguaLRomNameBranches.
Print Assumptions AguaLRomNameBranches.rom_name_anon_step.
Print Assumptions AguaLRomNameBranches.rom_name_number_step.
