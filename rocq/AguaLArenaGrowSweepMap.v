(** Transfer the complete sweep theorem to the original constructor growth
    locals, preserving its actual source heap and deferred-range results. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLMapState AguaLMapExec
  AguaLArenaGrowMarks AguaLArenaGrowSweepCode AguaLArenaGrowSweepStep AguaLArenaGrowSweepLoop.
Import X64Words AguaL AguaLMapSource AguaLMapState AguaLMapExec AguaLArenaGrowMarks
  AguaLArenaGrowSweepCode AguaLArenaGrowSweepStep AguaLArenaGrowSweepLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowSweepMap.
Theorem mapped_sweep_success p fuel f sa kind s r t : Injective f -> 0<U (locals s (f 1%nat)) ->
  exec p fuel (mapS f (sweepLoop sa kind)) s=Ok (r,t) ->
  r=Normal /\ (heap t,rangesOf (pullLocals f t))=sweepAt sa kind (pullLocals f s) /\
  locals t (f 3%nat)=W 0 /\ SweepFrame (pullLocals f s) (pullLocals f t).
Proof.
  intros Inj Positive Run.
  destruct (map_exec_success p fuel f (sweepLoop sa kind) s r t Inj Run) as [source [Source [Heap Locals]]].
  destruct (sweep_loop_success p fuel sa kind (pullLocals f s) r source Positive Source)
    as [Signal [Model [Counter Frame]]].
  split; [exact Signal|]; split.
  - unfold rangesOf; cbn [pullLocals locals]; rewrite Heap,!Locals; exact Model.
  - split; [rewrite Locals; exact Counter|]; unfold SweepFrame; intros j H Seven Value Key Hash Home A B C A0 A1 B0 B1.
    cbn [pullLocals locals]; rewrite Locals; apply Frame; assumption.
Qed.
Print Assumptions mapped_sweep_success.
End AguaLArenaGrowSweepMap.
