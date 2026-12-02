(** The tag-six dispatcher calls the exact stored member pointer vector
    and bound, retaining the returned count in its only destination slot. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLHoistPairTrace AguaLHoistDepsCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLHoistPairTrace AguaLHoistDepsCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistDepsBlock.
Local Opaque U W add readWord.
Theorem execution p fuel blockName s signal final:
 step p(exec p fuel)(Seq(blockCall blockName)(Return[Var 5]))s=Ok(signal,final)->
 exists returned after,
 invoke p(exec p fuel)blockName
 [locals s 0;locals s 1;locals s 3;locals s 4;locals s 5;
 readWord(heap s)(tier0 67)(add(locals s 2)(W 2));readWord(heap s)(tier0 67)(add(locals s 2)(W 3));W 0]s=Ok(returned,after)/\
 signal=Returned[walkCount returned]/\final=setLoc after 5(walkCount returned).
Proof.
 unfold blockCall;cbn[step evalE evalArgs evalBin bind].
 destruct(ld64(heap s)(tier0 67)(add(locals s 2)(W 2)))as[base|error]eqn:Base;cbn[bind];[|discriminate].
 destruct(ld64(heap s)(tier0 67)(add(locals s 2)(W 3)))as[bound|error]eqn:Bound;cbn[bind];[|discriminate].
 destruct(invoke p(exec p fuel)blockName[locals s 0;locals s 1;locals s 3;locals s 4;locals s 5;base;bound;W 0]s)
 as[[returned after]|error]eqn:Call;cbn[bind];[|discriminate].
 cbn[step evalE evalArgs bind retVal setLocs setLoc locals Nat.eqb hd tl].
 intro Run;injection Run as Signal Final;subst signal final.
 exists returned,after;split.
 - rewrite(front_id_ld64 _ _ _ _ Base),(front_id_ld64 _ _ _ _ Bound);exact Call.
 - split;reflexivity.
Qed.
End AguaLHoistDepsBlock.
Print Assumptions AguaLHoistDepsBlock.execution.
