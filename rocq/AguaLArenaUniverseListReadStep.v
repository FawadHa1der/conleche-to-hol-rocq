(** Every actual metadata-scan iteration preserves the entire heap and all
    push parameters, and computes one exact level hasParam OR contribution. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPool
 AguaLArenaLevelColumnCode AguaLArenaLevelColumnMap AguaLArenaUniverseListReadCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPool
 AguaLArenaLevelColumnCode AguaLArenaLevelColumnMap AguaLArenaUniverseListReadCode.
Unset Implicit Arguments.
Module AguaLArenaUniverseListReadStep.
Local Opaque U W.
Theorem universe_list_read_step p fuel table s r final:
 step p(exec p fuel)(universeListReadStep table)s=Ok(r,final)->
 r=Normal /\heap final=heap s /\
 locals final 7=evalBin BOr(locals s 7)(levelHasParam table(heap s)(poolRead(heap s)(add(locals s 1)(locals s 12)))) /\
 locals final 12=add(locals s 12)(W 1) /\(forall j,(j<7)%nat->locals final j=locals s j).
Proof.
 unfold universeListReadStep;cbn[step evalE evalBin bind];fold add;unfold ld64,checked.
 match goal with|-context[getZ ?xs ?index]=>destruct(getZ xs index)as[v|]eqn:Read;cbn[bind];[|discriminate]end.
 destruct(step p(exec p fuel)(universeListColumnRead table)(setLoc s 11 v))as[[sig mid]|err]eqn:Column;cbn[bind];[|discriminate].
 destruct(mapped_level_column_read p fuel universeListColumnLocal table(setLoc s 11 v)sig mid
  universe_list_column_injective Column)as[Signal[Memory[Value Frame]]].
 subst sig;cbn[bind step evalE evalBin];fold add.
 change(locals mid 13=levelHasParam table(heap s)v)in Value.
 assert(H7:locals mid 7=locals s 7)by(apply(Frame 7%nat);discriminate).
 assert(H12:locals mid 12=locals s 12)by(apply(Frame 12%nat);discriminate).
 intro Run;injection Run as Signal State;subst r final.
 split;[reflexivity|split;[exact Memory|]].
 cbn[setLoc locals Nat.eqb];rewrite H7,H12,Value.
 assert(Pool:poolRead(heap s)(add(locals s 1)(locals s 12))=v).
 { unfold poolRead,poolTier,poolIndex,readWord,getD;cbn[evalBin];fold add;rewrite Read;reflexivity. }
 rewrite Pool;split;[reflexivity|split;[reflexivity|]].
 intros j J;cbn[setLoc locals].
 assert(E12:Nat.eqb j 12=false)by(apply Nat.eqb_neq;lia).
 assert(E7:Nat.eqb j 7=false)by(apply Nat.eqb_neq;lia).
 rewrite E12,E7;rewrite(Frame j)by(change(j<>13%nat) || change(j<>8%nat) || change(j<>9%nat) || change(j<>10%nat);lia).
 cbn[setLoc locals];assert(E11:Nat.eqb j 11=false)by(apply Nat.eqb_neq;lia);rewrite E11;reflexivity.
Qed.
End AguaLArenaUniverseListReadStep.
Print Assumptions AguaLArenaUniverseListReadStep.universe_list_read_step.
