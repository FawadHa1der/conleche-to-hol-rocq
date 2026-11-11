(** The complete source tail after upper-half clearing: initialize the real
    scratch generation, sweep, and reinsert both marked ranges. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaGrowMarks
  AguaLArenaGrowInit AguaLArenaGrowSweepModel AguaLArenaGrowSweepCode AguaLArenaGrowSweepStep
  AguaLArenaGrowSweepLoop AguaLArenaRehashStep AguaLArenaRehashRanges.
Import X64Words AguaL AguaLArenaMemory AguaLArenaGrowMarks AguaLArenaGrowInit
  AguaLArenaGrowSweepModel AguaLArenaGrowSweepCode AguaLArenaGrowSweepStep AguaLArenaGrowSweepLoop
  AguaLArenaRehashStep AguaLArenaRehashRanges.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowTail.
Definition growTail sa kind := Seq growInit (Seq (sweepLoop sa kind) (rangesCode sa kind)).
Definition afterClear kind a n2 n ob bt m :=
  let swept:=sweep kind a n2 n ob bt n (MarkRanges (W 0) (W 0) (W 0) (W 0)) m in
  rangesModel kind a n2 n ob bt (snd swept) (fst swept).
Definition tailModel sa kind s := afterClear kind (tierA sa (locals s 0)) (locals s 1)
  (locals s 2) (locals s 5) (mul (readWord (heap s) (tier0 1) (W 62)) (locals s 0)) (heap s).
Definition TailFrame s t := forall j,
  j=0%nat \/ j=1%nat \/ j=2%nat \/ j=4%nat \/ j=5%nat \/ (21<j)%nat -> locals t j=locals s j.
Local Opaque U W add mul sub.
Lemma tail_model_sweep sa kind s mid :
  (heap mid,rangesOf mid)=sweepAt sa kind (growInitState s) ->
  SweepFrame (growInitState s) mid -> tailModel sa kind s=rangesAt sa kind mid.
Proof.
  intros Sweep Frame; unfold tailModel,afterClear.
  change (rangesModel kind (tierA sa (locals s 0)) (locals s 1) (locals s 2) (locals s 5)
    (mul (readWord (heap s) (tier0 1) (W 62)) (locals s 0))
    (snd (sweepAt sa kind (growInitState s))) (fst (sweepAt sa kind (growInitState s)))=rangesAt sa kind mid).
  rewrite <-Sweep; cbn [fst snd]; unfold rangesAt.
  rewrite (Frame 0%nat),(Frame 1%nat),(Frame 2%nat),(Frame 5%nat),(Frame 14%nat) by discriminate; reflexivity.
Qed.
Theorem grow_tail_success p fuel sa kind s r t : 0<U (locals s 1) ->
  step p (exec p fuel) (growTail sa kind) s=Ok (r,t) ->
  r=Normal /\ tailModel sa kind s=Some (heap t) /\ TailFrame s t.
Proof.
  intros Positive Run; cbn [growTail step] in Run.
  destruct (step p (exec p fuel) growInit s) as [[signal ready]|err] eqn:Init;
    cbn [bind] in Run; [|discriminate].
  destruct (grow_init_success p (exec p fuel) s signal ready Init) as [Signal State]; subst signal ready.
  destruct (step p (exec p fuel) (sweepLoop sa kind) (growInitState s)) as [[signal mid]|err] eqn:Sweep;
    cbn [bind] in Run; [|discriminate].
  destruct (sweep_loop_success p (Datatypes.S fuel) sa kind (growInitState s) signal mid Positive Sweep)
    as [Signal [Model [Counter Frame]]]; subst signal.
  destruct (ranges_code_success p fuel sa kind mid r t Run) as [Signal [Result Last]].
  split; [exact Signal|]; split.
  - rewrite (tail_model_sweep sa kind s mid Model Frame); exact Result.
  - unfold TailFrame; intros j Keep.
    rewrite Last by lia; rewrite Frame by lia; apply grow_init_other; lia.
Qed.
Print Assumptions grow_tail_success.
End AguaLArenaGrowTail.
