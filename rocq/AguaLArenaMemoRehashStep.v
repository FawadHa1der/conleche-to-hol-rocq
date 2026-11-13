(** A complete actual rehash iteration either skips a dead/tombstone record
    or performs its checked relocation, then advances the old-region cursor. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoMoveCode AguaLArenaMemoMoveBlock
  AguaLArenaMemoRehashCode AguaLArenaMemoRehashModel AguaLArenaMemoRehashState AguaLArenaMemoRehashCond.
Import ListNotations X64Words AguaL AguaLArenaMemoMoveCode AguaLArenaMemoMoveBlock
  AguaLArenaMemoRehashCode AguaLArenaMemoRehashModel AguaLArenaMemoRehashState AguaLArenaMemoRehashCond.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoRehashStep.
Local Opaque U W add memoRehashCond memoMoveBlock memoRehashAdvance memoRehashNext.
Theorem memo_rehash_step p fuel array s r final : U (locals s 3)<U (locals s 7) ->
  step p (exec p fuel) (memoRehashStep array) s=Ok(r,final) ->
  r=Normal /\ (forall x,(x<9)%nat -> x<>3%nat -> x<>4%nat -> x<>5%nat -> locals final x=locals s x) /\
  locals final 3=add (locals s 3) (W 1) /\ memoRehashAt array s=memoRehashAt array final.
Proof.
  intros Less Run;unfold memoRehashStep in Run;cbn [step] in Run.
  destruct (evalC (memoRehashCond array) s) as [live|error] eqn:Read;cbn [bind] in Run;[|discriminate].
  pose proof (memo_rehash_cond array s live Read) as Live.
  destruct live.
  - destruct (step p (exec p fuel) (memoMoveBlock array) s) as [[signal mid]|error] eqn:Move;cbn [bind] in Run;[|discriminate].
    destruct (memo_move_block p fuel array s signal mid Move) as [Signal [Fields [Count [slot [depth [Model [Slot Memory]]]]]]];subst signal.
    rewrite memo_rehash_advance in Run;injection Run as Signal State;subst r final.
    split;[reflexivity|split].
    + intros x Range X Y Z;rewrite memo_rehash_next_other by exact X;apply Fields;assumption.
    + split.
      * rewrite memo_rehash_next_cursor,Fields by lia;reflexivity.
      * unfold memoRehashAt;rewrite memo_rehash_next_heap,memo_rehash_next_cursor.
        rewrite (memo_rehash_next_other mid 6%nat),(memo_rehash_next_other mid 7%nat),
          (memo_rehash_next_other mid 8%nat),(memo_rehash_next_other mid 5%nat) by discriminate.
        rewrite (Fields 6%nat),(Fields 7%nat),(Fields 8%nat),(Fields 3%nat) by lia.
        rewrite Count,Memory;rewrite memo_move_probe_model in Model.
        exact (memo_rehash_move array (locals s 6) (locals s 7) (locals s 8) (locals s 3) (locals s 5)
          (heap s) slot depth Less Live Model).
  - cbn [step bind] in Run;rewrite memo_rehash_advance in Run;injection Run as Signal State;subst r final.
    split;[reflexivity|split].
    + intros x Range X Y Z;apply memo_rehash_next_other;exact X.
    + split;[apply memo_rehash_next_cursor|].
      unfold memoRehashAt;rewrite memo_rehash_next_heap,memo_rehash_next_cursor.
      rewrite (memo_rehash_next_other s 6%nat),(memo_rehash_next_other s 7%nat),
        (memo_rehash_next_other s 8%nat),(memo_rehash_next_other s 5%nat) by discriminate.
      apply memo_rehash_skip;assumption.
Qed.
Print Assumptions memo_rehash_step.
End AguaLArenaMemoRehashStep.
