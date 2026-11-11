(** Complete finite top-down sweep execution, including checked source
    loads, concrete hashes, nonwrapping probes, placement and mark ranges. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowMarks
  AguaLArenaGrowZeroLoop AguaLArenaGrowSweepModel AguaLArenaGrowSweepCode AguaLArenaGrowSweepStep.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowMarks
  AguaLArenaGrowZeroLoop AguaLArenaGrowSweepModel AguaLArenaGrowSweepCode AguaLArenaGrowSweepStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowSweepLoop.
Definition sweepAt sa kind s := sweep kind (tierA sa (locals s 0)) (locals s 1) (locals s 2)
  (locals s 5) (locals s 14) (locals s 3) (rangesOf s) (heap s).
Local Opaque U W add sub mul.
Lemma sweep_equation kind a n2 n ob bt h ranges m : U h<>0 ->
  sweep kind a n2 n ob bt h ranges m=
  let next:=sweepSlot kind a n2 n ob bt (sub h (W 1)) ranges m in
  sweep kind a n2 n ob bt (sub h (W 1)) (snd next) (fst next).
Proof. intro Nonzero; unfold sweep; rewrite decrement_count by exact Nonzero; reflexivity. Qed.
Lemma sweep_step_model sa kind s t : U (locals s 3)<>0 ->
  (heap t,rangesOf t)=sweepSlotAt sa kind s ->
  locals t 3=sub (locals s 3) (W 1) -> SweepFrame s t -> sweepAt sa kind s=sweepAt sa kind t.
Proof.
  intros Nonzero Model Counter Frame; unfold sweepAt at 1; rewrite sweep_equation by exact Nonzero.
  unfold sweepSlotAt in Model; rewrite <-Model; cbn [fst snd]; unfold sweepAt.
  rewrite Counter; unfold SweepFrame in Frame; rewrite !Frame by discriminate; reflexivity.
Qed.
Theorem sweep_loop_success p fuel sa kind s r t : 0<U (locals s 1) ->
  exec p fuel (sweepLoop sa kind) s=Ok (r,t) ->
  r=Normal /\ (heap t,rangesOf t)=sweepAt sa kind s /\ locals t 3=W 0 /\ SweepFrame s t.
Proof.
  revert s r t; induction fuel as [|fuel IH]; intros s r t Positive Run; [discriminate|].
  change (step p (exec p fuel) (sweepLoop sa kind) s=Ok (r,t)) in Run.
  cbn [sweepLoop step evalC evalE evalCmp bind] in Run; unfold eqb in Run; rewrite zero_unsigned in Run.
  destruct (U (locals s 3)=?0) eqn:Counter; cbn [bind] in Run.
  - apply Z.eqb_eq in Counter; inversion Run; subst r t; split; [reflexivity|]; split.
    + unfold sweepAt,sweep; rewrite Counter; reflexivity.
    + split; [apply U_injective; rewrite zero_unsigned; exact Counter|unfold SweepFrame; reflexivity].
  - apply Z.eqb_neq in Counter.
    destruct (step p (exec p fuel) (sweepBody sa kind) s) as [[signal mid]|err] eqn:Body;
      cbn [bind] in Run; [|discriminate].
    destruct (sweep_step_success p fuel sa kind s signal mid Positive Body) as [Signal [Model [Next Frame]]]; subst signal.
    change (exec p fuel (sweepLoop sa kind) mid=Ok (r,t)) in Run.
    assert (P:0<U (locals mid 1)) by (rewrite Frame by discriminate; exact Positive).
    destruct (IH mid r t P Run) as [Signal [Outcome [Zero Last]]].
    split; [exact Signal|]; split; [rewrite (sweep_step_model sa kind s mid Counter Model Next Frame); exact Outcome|].
    split; [exact Zero|]; unfold SweepFrame in *; intros; rewrite Last,Frame by assumption; reflexivity.
Qed.
Print Assumptions sweep_loop_success.
End AguaLArenaGrowSweepLoop.
