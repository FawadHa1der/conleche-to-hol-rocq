(** The same five stores, descriptor load and unsigned length branch in
    both semantics.  Even the short path executes through its ca_error
    jump. No pin byte or loop step is assumed at this boundary. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryOwnership
  X64SetupStoreBytes X64CheckModeEntry X64CheckACapBytes X64CheckACapInput
  X64CapEpilogue X64PinFrame X64CheckAPinBytes X64CheckAPinStart
  X64PinLoopFrame X64PinObservation X64DriverPinStart X64PinNumericBytes
  AguaLPhysicalLayout AguaLPhysicalCallPush AguaLCheckLoadedCapacity AguaCheckerTable.
Import X64Words X64 X64Proofs X64Memory X64MemoryOwnership
  X64SetupStoreBytes X64CheckModeEntry X64CheckACapBytes X64CheckACapInput
  X64CapEpilogue X64PinFrame X64CheckAPinBytes X64CheckAPinStart
  X64PinLoopFrame X64PinObservation X64DriverPinStart X64PinNumericBytes
  AguaLPhysicalLayout AguaLPhysicalCallPush AguaLCheckLoadedCapacity.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PinNumericStart.
Local Opaque loaded checkerTable.

Lemma paired_pin_stores b G m d n Q :
  PinFits b -> LayoutOk G -> PinOffStack b G -> PinFrame G m d -> PinImage b (dmem d) ->
  (PinFrame G m (pinInit d) -> PinImage b (dmem (pinInit d)) ->
    PinPath b n Q (State (pinInit d) (pinOffset b 41))) ->
  PinPath b (5+n) Q (State d (afterCapCall b)).
Proof.
  intros Fits Layout Apart F0 I0 Next. rewrite <- pin_start.
  eapply (pin_pair_step b _ _ _ _ _ _ (pin_code_0 b)); [exact Fits|exact I0|].
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. rewrite pin_sp16.
  apply writeMem_wp. split; [exact (pin_owned G m d 16 Layout F0 ltac:(lia))|].
  pose (d1 := pinWrite d 16 (regs d RAX)).
  destruct (pin_written b G m d 16 (regs d RAX) Layout Apart ltac:(lia) F0 I0) as [F1 I1].
  eapply (pin_pair_step b _ _ d1 _ _ _ (pin_code_5 b)); [exact Fits|exact I1|].
  cbn [interp readOp writeRM]. rewrite pin_sp40.
  apply writeMem_wp. split; [exact (pin_owned G m d1 40 Layout F1 ltac:(lia))|].
  pose (d2 := pinWrite d1 40 (W 0)).
  destruct (pin_written b G m d1 40 (W 0) Layout Apart ltac:(lia) F1 I1) as [F2 I2].
  eapply (pin_pair_step b _ _ d2 _ _ _ (pin_code_14 b)); [exact Fits|exact I2|].
  cbn [interp readOp writeRM]. rewrite pin_sp40.
  apply writeMem_wp. split; [exact (pin_owned G m d2 40 Layout F2 ltac:(lia))|].
  pose (d3 := pinWrite d2 40 (W 0)).
  destruct (pin_written b G m d2 40 (W 0) Layout Apart ltac:(lia) F2 I2) as [F3 I3].
  eapply (pin_pair_step b _ _ d3 _ _ _ (pin_code_23 b)); [exact Fits|exact I3|].
  cbn [interp readOp writeRM]. rewrite pin_sp40.
  apply writeMem_wp. split; [exact (pin_owned G m d3 40 Layout F3 ltac:(lia))|].
  pose (d4 := pinWrite d3 40 (W 0)).
  destruct (pin_written b G m d3 40 (W 0) Layout Apart ltac:(lia) F3 I3) as [F4 I4].
  eapply (pin_pair_step b _ _ d4 _ _ _ (pin_code_32 b)); [exact Fits|exact I4|].
  cbn [interp readOp writeRM]. rewrite pin_sp40.
  apply writeMem_wp. split; [exact (pin_owned G m d4 40 Layout F4 ltac:(lia))|].
  pose (d5 := pinWrite d4 40 (W 0)).
  destruct (pin_written b G m d4 40 (W 0) Layout Apart ltac:(lia) F4 I4) as [F5 I5].
  exact (Next F5 I5).
Qed.

Lemma paired_pin_compare_path b G input pins init (Q:state -> Prop) :
  PinFits b -> layoutTable G = checkerTable ->
  Z.of_nat (List.length pins) < wordModulus ->
  PinFrame G (loaded input pins) init -> PinImage b (dmem init) ->
  (let t := pinCompared init (List.length pins) in
   PinFrame G (loaded input pins) t -> PinImage b (dmem t) ->
   Q (State t (if Z.of_nat (List.length pins) <? 21375 then pinErrorPC b else pinOffset b 61))) ->
  PinPath b (if Z.of_nat (List.length pins) <? 21375 then 3%nat else 2%nat) Q
    (State init (pinOffset b 41)).
Proof.
  intros Fits Table Size Written Bytes Next.
  pose (t := pinCompared init (List.length pins)).
  assert (Keep : PinFrame G (loaded input pins) t).
  { destruct Written. constructor; assumption. }
  specialize (Next Keep Bytes).
  assert (Flag : test CAE (status t) = negb (Z.of_nat (List.length pins) <? 21375)).
  { unfold t,pinCompared. cbn [status setFlags]. rewrite cmp_unsigned_above_equal.
    rewrite address_value by exact Size. reflexivity. }
  pose proof (pin_length G input pins _ Table Written) as Read.
  destruct (Z.of_nat (List.length pins) <? 21375) eqn:Short.
  all: eapply (pin_pair_step b _ _ _ _ _ _ (pin_code_41 b)); [exact Fits|exact Bytes|].
  all: cbn [interp readRM]; apply readMem_wp; exists (U (address (List.length pins)));
    split; [exact Read|rewrite W_U; cbn [readOp All]].
  all: eapply (pin_pair_step b _ _ t _ _ _ (pin_code_52 b)); [exact Fits|exact Bytes|].
  all: cbn [interp]; rewrite Flag; cbn [negb All].
  - eapply (pin_pair_step b _ _ t _ _ _ (pin_code_54 b)); [exact Fits|exact Bytes|exact Next].
  - exact Next.
Qed.

Lemma paired_pin_start_path b G input pins d (Q:state -> Prop) :
  PinFits b -> LayoutOk G -> layoutTable G = checkerTable ->
  Z.of_nat (List.length pins) < wordModulus ->
  PinOffStack b G -> PinFrame G (loaded input pins) d -> PinImage b (dmem d) ->
  (let t := pinCompared (pinInit d) (List.length pins) in
   PinFrame G (loaded input pins) t -> PinImage b (dmem t) ->
   Q (State t (if Z.of_nat (List.length pins) <? 21375 then pinErrorPC b else pinOffset b 61))) ->
  PinPath b (if Z.of_nat (List.length pins) <? 21375 then 8%nat else 7%nat) Q
    (State d (afterCapCall b)).
Proof.
  intros Fits Layout Table Size Apart Frame Image Next.
  replace (if Z.of_nat (List.length pins) <? 21375 then 8%nat else 7%nat) with
    (5 + (if (Z.of_nat (List.length pins) <? 21375)%Z then 3 else 2))%nat
    by (destruct (Z.of_nat (List.length pins) <? 21375); reflexivity).
  eapply paired_pin_stores; [exact Fits|exact Layout|exact Apart|exact Frame|exact Image|].
  intros Written Bytes.
  exact (paired_pin_compare_path b G input pins (pinInit d) Q Fits Table Size Written Bytes Next).
Qed.

Definition BeganPins b G input pins initial returned out :=
  PinOutcome b G input pins initial returned out /\
  LoopFrame G (loaded input pins) (machine out) 0.

Theorem matched_pin_guard b G sp ready input pins before initial start returned :
  let m := loaded input pins in
  PinFits b -> LayoutOk G -> layoutTable G = checkerTable ->
  Z.of_nat (List.length pins) < wordModulus -> PinOffStack b G ->
  AtCheckA b G sp ready m before initial ->
  AtCapCheck b G m (machine initial) start ->
  CapReturned (machine start) (afterCapCall b) returned ->
  PinImage b (dmem (machine returned)) ->
  PinPath b (pinSteps (List.length pins))
    (BeganPins b G input pins initial returned) returned.
Proof.
  intros m Fits Layout Table Size Apart Entry Cap Return Bytes.
  destruct (pin_return_frame b G sp ready m before initial start returned
    Layout Entry Cap Return) as [At Frame].
  assert (Room : CallRoom G (machine returned)).
  { pose proof (branch_bounds b G sp ready m before initial Entry) as Bounds.
    pose proof (cap_distance b G sp ready m before initial Layout Entry) as Space.
    unfold CallRoom. rewrite (pin_caller_stack _ _ _ _ _ _ Cap Return).
    exact (proj2 (cap_locals_bounds G (machine initial) (address (stackLow G))
      Bounds ltac:(lia))). }
  destruct returned as [d p]. cbn [pc] in At. subst p.
  unfold pinSteps.
  eapply (paired_pin_start_path b G input pins d); [exact Fits|exact Layout|exact Table|
    exact Size|exact Apart|exact Frame|exact Bytes|].
  cbn zeta. intros Kept Code. split.
  - refine (conj eq_refl (conj eq_refl (conj Kept (conj Code _)))).
    exact (pin_observation b G sp ready input pins before initial d Layout Table Apart
      Size Entry Room Kept Code).
  - exact (pin_loop_init G m d (List.length pins) Kept Room).
Qed.
End X64PinNumericStart.
