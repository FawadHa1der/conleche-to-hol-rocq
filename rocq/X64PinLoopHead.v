(** Actual check_a loop from the counter test through the first possible
    mismatch jump. Both input and ROM byte loads use the live registers.
    An equal pair falls through to the counter increment. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64CheckAPinBytes
  X64CheckAPinStart X64PinLoopFrame X64PinReads AguaLPhysicalLayout
  AguaLCheckLoadedCapacity AguaCheckerTable AguaCheckerInlinedData.
Import X64Words X64 X64Proofs X64CheckAPinBytes X64CheckAPinStart
  X64PinLoopFrame X64PinReads AguaLPhysicalLayout AguaLCheckLoadedCapacity.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PinLoopHead.
Local Opaque loaded checkerTable AguaCheckerInlinedData0001.

Lemma pin_loop_test d i : Z.of_nat i < 21375 ->
  test CAE (status (pinCompared d i)) = false.
Proof.
  intro Inside. unfold pinCompared. cbn [status setFlags].
  rewrite cmp_unsigned_above_equal, address_value by (unfold wordModulus; lia).
  change (U (W 21375)) with 21375.
  rewrite (proj2 (Z.ltb_lt _ _) Inside). reflexivity.
Qed.

Lemma pin_byte_test x y :
  let a := W (UB x) in let c := W (UB y) in
  test CNE (subFlags a c (sub a c)) = negb (Z.eqb (UB x) (UB y)).
Proof.
  cbn [test]. rewrite sub_zero_equal, !U_W.
  pose proof (UB_range x). pose proof (UB_range y).
  rewrite !Z.mod_small by (unfold wordModulus; lia). reflexivity.
Qed.

Theorem pin_loop_head b G input pins d i x y n (Q : state -> Prop) :
  layoutTable G = checkerTable ->
  Z.of_nat (List.length pins) < wordModulus ->
  (21375 <= List.length pins)%nat -> (i < 21375)%nat ->
  nth_error pins i = Some x -> nth_error AguaCheckerInlinedData0001 i = Some y ->
  LoopFrame G (loaded input pins) d i -> PinImage b (dmem d) ->
  (forall t, PinKeeps d t -> LoopFrame G (loaded input pins) t i -> PinImage b (dmem t) ->
    pinRun b n Q (State t (if Z.eqb (UB x) (UB y) then pinOffset b 135 else pinErrorPC b))) ->
  pinRun b (13+n) Q (State d (pinOffset b 61)).
Proof.
  intros Table Size Long Inside Input ROM Frame Image Next.
  pose proof (Nat.lt_le_trans _ _ _ Inside Long) as Below.
  apply Nat2Z.inj_lt in Below. clear Long.
  apply pin_iteration_bound in Inside.
  assert (IndexValue : U (address i) = Z.of_nat i) by (apply address_value; lia).
  pose proof (loop_index G _ d i Frame) as Index.

  (* i < 21375, so the exit JAE falls through. *)
  eapply (pin_step b _ _ d _ _ _ (pin_op_61 b)); [exact Image|].
  cbn [interp readRM]. apply readMem_wp. exists (Z.of_nat i).
  split; [rewrite pin_sp40; exact Index|cbn [readOp All]].
  eapply (pin_step b _ _ (pinCompared d i) _ _ _ (pin_op_70 b)); [exact Image|].
  cbn [interp]. rewrite (pin_loop_test d i Inside). cbn [All].

  (* Reload the index and compare with the runtime pins length. *)
  eapply (pin_step b _ _ _ _ _ _ (pin_op_72 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (Z.of_nat i).
  split; [rewrite pin_sp40; exact Index|rewrite writeReg64; cbn [All]].
  pose (d1 := setReg (pinCompared d i) RAX (address i)).
  eapply (pin_step b _ _ d1 _ _ _ (pin_op_77 b)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp readRM].
  apply readMem_wp. exists (U (address (List.length pins))). split.
  { exact (loop_length G input pins d i d1 Table Frame eq_refl eq_refl). }
  rewrite W_U. cbn [All].
  pose (limit := address (List.length pins)).
  pose (d2 := setFlags d1 (subFlags (address i) limit (sub (address i) limit))).
  assert (Safe : test CAE (status d2) = false).
  { unfold d2, limit. cbn [status setFlags].
    rewrite cmp_unsigned_above_equal, IndexValue, address_value by exact Size.
    rewrite (proj2 (Z.ltb_lt _ _) Below). reflexivity. }
  eapply (pin_step b _ _ d2 _ _ _ (pin_op_84 b)); [exact Image|].
  cbn [interp]. rewrite Safe. cbn [All].

  (* MOV loads the descriptor pointer. MOVZX loads pins[i] into RAX. *)
  eapply (pin_step b _ _ d2 _ _ _ (pin_op_90 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (pinBase G)). split.
  { exact (loop_base G input pins d i d2 Table Frame eq_refl eq_refl). }
  rewrite W_U, writeReg64. cbn [All].
  pose (d3 := setReg d2 RCX (pinBase G)).
  eapply (pin_step b _ _ d3 _ _ _ (pin_op_94 b)); [exact Image|].
  cbn [interp]. apply readMem_wp. exists (UB x). split.
  { exact (loop_pin G input pins d i d3 x Table Frame eq_refl eq_refl IndexValue Input). }
  cbn [All].

  (* Check the ROM index before reading the byte at R15 + 21507 + i. *)
  eapply (pin_step b _ _ _ _ _ _ (pin_op_99 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (Z.of_nat i).
  split; [rewrite pin_sp40; exact Index|rewrite writeReg64; cbn [All]].
  pose (d4 := setReg (setReg d3 RAX (W (UB x))) RCX (address i)).
  eapply (pin_step b _ _ d4 _ _ _ (pin_op_104 b)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp All].
  eapply (pin_step b _ _ (pinCompared d4 i) _ _ _ (pin_op_111 b)); [exact Image|].
  cbn [interp]. rewrite (pin_loop_test d4 i Inside). cbn [All].
  pose (d5 := pinCompared d4 i).
  eapply (pin_step b _ _ d5 _ _ _ (pin_op_117 b)); [exact Image|].
  cbn [interp]. apply readMem_wp. exists (UB y). split.
  { exact (loop_rom G input pins d i d5 y Table Frame eq_refl eq_refl IndexValue ROM). }
  cbn [All].

  (* CMP/JNE branches on exactly the two bytes just read. *)
  pose (d6 := setReg d5 RCX (W (UB y))).
  eapply (pin_step b _ _ d6 _ _ _ (pin_op_126 b)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64. cbn [All].
  pose (t := setFlags d6 (subFlags (W (UB x)) (W (UB y)) (sub (W (UB x)) (W (UB y))))).
  assert (Choice : test CNE (status t) = negb (Z.eqb (UB x) (UB y)))
    by exact (pin_byte_test x y).
  assert (Keep : LoopFrame G (loaded input pins) t i).
  { apply (pin_loop_transport G _ d t i Frame); reflexivity. }
  assert (Stable : PinKeeps d t) by (split; reflexivity).
  specialize (Next t Stable Keep Image).
  eapply (pin_step b _ _ t _ _ _ (pin_op_129 b)); [exact Image|].
  cbn [interp]. rewrite Choice. destruct (Z.eqb (UB x) (UB y)); exact Next.
Qed.
End X64PinLoopHead.
Print Assumptions X64PinLoopHead.pin_loop_head.
