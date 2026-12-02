(** A physical ordinary-field call has the original argument order and
    changes only the caller count slot after the invoked walk returns. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLHoistPairTrace AguaLHoistDepsCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLHoistPairTrace AguaLHoistDepsCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistDepsField.
Local Opaque U W add readWord.
Theorem execution p fuel walkName offset s signal final:
 step p(exec p fuel)(fieldCall walkName offset)s=Ok(signal,final)->
 signal=Normal/\exists returned after,
 invoke p(exec p fuel)walkName
 [readWord(heap s)(tier0 67)(add(locals s 2)(W offset));locals s 1;locals s 0;locals s 3;locals s 4;locals s 5;W 4000000000]s=Ok(returned,after)/\
 final=setLoc after 5(walkCount returned)/\locals after=locals s.
Proof.
 unfold fieldCall;cbn[step evalE evalArgs evalBin bind].
 destruct(ld64(heap s)(tier0 67)(add(locals s 2)(W offset)))as[key|error]eqn:Read;cbn[bind];[|discriminate].
 destruct(invoke p(exec p fuel)walkName[key;locals s 1;locals s 0;locals s 3;locals s 4;locals s 5;W 4000000000]s)
 as[[returned after]|error]eqn:Call;cbn[bind];[|discriminate].
 intro Run;injection Run as Signal Final;subst signal final.
 split;[reflexivity|exists returned,after;split].
 - rewrite(front_id_ld64 _ _ _ _ Read);exact Call.
 - split;[reflexivity|exact(@invoke_locals p(exec p fuel)walkName _ s returned after Call)].
Qed.
End AguaLHoistDepsField.
Print Assumptions AguaLHoistDepsField.execution.
