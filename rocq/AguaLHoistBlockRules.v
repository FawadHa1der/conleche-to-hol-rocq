(** The exact recursor branch either preserves the current state or
    invokes the stored rule vector and updates only the caller count slot. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet AguaLHoistPairTrace AguaLHoistBlockCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet AguaLHoistPairTrace AguaLHoistBlockCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistBlockRules.
Local Opaque U W add readWord X64Words.eqb.
Theorem execution p fuel rulesName s signal final:
 step p(exec p fuel)(blockRules rulesName)s=Ok(signal,final)->
 signal=Normal/\RulePart p rulesName(locals s 0)(locals s 1)(locals s 2)(locals s 3)(locals s 8)(locals s 4)(heap s)(locals final 4)(heap final)/\
 (forall i,i<>4%nat->locals final i=locals s i).
Proof.
 unfold blockRules;cbn[step evalC evalCmp evalE evalArgs evalBin bind].
 destruct(ld64(heap s)(tier0 68)(locals s 8))as[tag|error]eqn:Tag;cbn[bind];[|discriminate].
 destruct(X64Words.eqb tag(W 5))eqn:Kind;cbn[step evalArgs evalE evalBin bind].
 - destruct(ld64(heap s)(tier0 68)(add(locals s 8)(W 7)))as[base|error]eqn:Base;cbn[bind];[|discriminate].
   destruct(ld64(heap s)(tier0 68)(add(locals s 8)(W 8)))as[count|error]eqn:Count;cbn[bind];[|discriminate].
   destruct(invoke p(exec p fuel)rulesName[locals s 0;locals s 1;locals s 2;locals s 3;locals s 4;base;count;W 0]s)
   as[[returned after]|error]eqn:Call;cbn[bind];[|discriminate].
   intro Run;injection Run as Signal Final;subst signal final.
   pose proof(@invoke_locals p(exec p fuel)rulesName _ s returned after Call)as Locals.
   cbn[setLocs setLoc locals heap hd tl Nat.eqb];split;[reflexivity|split].
   + eapply AguaLHoistBlockCode.call with(start:=s)(after:=after).
     * rewrite(front_id_ld64 _ _ _ _ Tag);exact Kind.
     * reflexivity.
     * rewrite(front_id_ld64 _ _ _ _ Base),(front_id_ld64 _ _ _ _ Count);exact Call.
   + intros i Other;assert(Test:(i=?4)%nat=false)by(apply Nat.eqb_neq;exact Other);rewrite Test,Locals;reflexivity.
 - intro Run;injection Run as Signal Final;subst signal final;split;[reflexivity|split].
   + apply AguaLHoistBlockCode.skip;rewrite(front_id_ld64 _ _ _ _ Tag);exact Kind.
   + intros;reflexivity.
Qed.
End AguaLHoistBlockRules.
Print Assumptions AguaLHoistBlockRules.execution.
