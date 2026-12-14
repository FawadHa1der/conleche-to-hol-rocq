(** Actual check_a loop back-edge, checker.s lines 49962–49965.
    ADD reads and rewrites the same owned stack word. The subsequent
    SUB, JB and JMP all fetch from the updated memory. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckAPinBytes
  X64CheckAPinStart AguaLCompilerLeaf AguaLCompilerFuel AguaLPhysicalLayout
  X64PinLoopFrame.
Import X64Words X64 X64Memory X64CheckAPinBytes X64CheckAPinStart
  AguaLCompilerLeaf AguaLCompilerFuel AguaLPhysicalLayout X64PinLoopFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PinLoopTail.

Lemma pin_counter_add b d i n Q :
  PinImage b (dmem d) ->
  load 8 (dmem d) (offset (regs d RSP) 40) = Some (Z.of_nat i) ->
  pinRun b n Q (State (pinIncrement d i) (pinOffset b 141)) ->
  pinRun b (Datatypes.S n) Q (State d (pinOffset b 135)).
Proof.
  intros Image Read Next.
  eapply (pin_step b _ _ d _ _ _ (pin_op_135 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (Z.of_nat i). split.
  - rewrite pin_sp40. exact Read.
  - cbn [writeRM]. rewrite pin_sp40. apply writeMem_wp. split.
    + exists (Z.of_nat i). exact Read.
    + exact Next.
Qed.

Lemma pin_burn_back b d n Q :
  0 < U (regs d R14) -> PinImage b (dmem d) ->
  pinRun b n Q (State (burned d) (pinOffset b 61)) ->
  pinRun b (3+n) Q (State d (pinOffset b 141)).
Proof.
  intros Fuel Image Next.
  eapply (pin_step b _ _ d _ _ _ (pin_op_141 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (pinRun b (2+n) Q (State (burned d) (pinOffset b 145))).
  eapply (pin_step b _ _ _ _ _ _ (pin_op_145 b)); [exact Image|].
  cbn [interp]. rewrite empty_carry.
  assert (NZ : (U (regs d R14) =? 0) = false) by (apply Z.eqb_neq; lia).
  rewrite NZ. cbn [All].
  eapply (pin_step b _ _ _ _ _ _ (pin_op_151 b)); [exact Image|exact Next].
Qed.

Theorem pin_loop_next b G m d i n Q :
  LayoutOk G -> PinOffStack b G -> (i < 21375)%nat ->
  LoopFrame G m d i -> PinImage b (dmem d) ->
  (forall t, PinKeeps d t -> LoopFrame G m t (Datatypes.S i) -> PinImage b (dmem t) ->
    pinRun b n Q (State t (pinOffset b 61))) ->
  pinRun b (4+n) Q (State d (pinOffset b 135)).
Proof.
  intros Layout Apart Inside Frame Image Next.
  destruct (pin_loop_increment b G m d i Layout Apart Inside Frame Image)
    as [After Code].
  apply (pin_counter_add b d i (3+n)%nat Q Image (loop_index G m d i Frame)).
  apply (pin_burn_back b (pinIncrement d i) n Q).
  - exact (pin_increment_fuel G m d i Inside Frame).
  - rewrite burned_memory in Code. exact Code.
  - exact (Next _ (increment_keeps d i) After Code).
Qed.
End X64PinLoopTail.
Print Assumptions X64PinLoopTail.pin_loop_next.
