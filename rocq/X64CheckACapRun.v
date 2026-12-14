(** Nine actual steps in check_a. The stack check, argument spill and
    fuel check precede the CALL. The extra word of stack ownership needed
    by CALL is proved to survive the spill. Instruction fetch always uses
    the current data memory. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryOwnership
  X64CallHoare X64CompilerBin X64SetupStoreBytes X64CheckerCallBytes
  X64CheckModeBytes X64CheckACapBytes AguaLCompilerLeaf AguaLCompilerFuel.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryOwnership
  X64CallHoare X64CompilerBin X64SetupStoreBytes X64CheckerCallBytes
  X64CheckModeBytes X64CheckACapBytes AguaLCompilerLeaf AguaLCompilerFuel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckACapRun.

Definition capTested d limit :=
  let dist := sub (regs d RSP) limit in
  setFlags (setReg (setReg d RAX (regs d RSP)) RAX dist)
    (subFlags dist (W 128) (sub dist (W 128))).
Definition capReserved d :=
  let old := regs d RSP in
  setReg (setFlags d (subFlags old (W 56) (sub old (W 56)))) RSP (sub old (W 56)).
Definition capSpilled d :=
  setMem d (store 8 (dmem d) (regs d RSP) (U (regs d RDI))).
Definition capLocals d limit := capReserved (capTested d limit).
Definition capPrepared d limit := burned (capSpilled (capLocals d limit)).
Definition capState b d limit := callState (capPrepared d limit) (afterCapCall b).

Definition CapApart b a :=
  forall i j, (i < 42)%nat -> (j < 8)%nat -> capOffset b i <> offset a j.
Record CapInput b d limit : Prop := {
  cap_limit : load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit);
  cap_room : U limit + 128 <= U (regs d RSP);
  cap_fuel : 0 < U (regs d R14);
  cap_slot_owned : exists old, load 8 (dmem d) (sub (regs d RSP) (W 56)) = Some old;
  cap_slot_apart : CapApart b (sub (regs d RSP) (W 56));
  cap_push_owned : exists old,
    load 8 (dmem d) (sub (sub (regs d RSP) (W 56)) (W 8)) = Some old
}.

Lemma cap_enough d limit : U limit + 128 <= U (regs d RSP) ->
  test CB (status (capTested d limit)) = false.
Proof.
  intro Room. unfold capTested. cbn [setFlags status]. rewrite cmp_unsigned_below.
  apply Z.ltb_ge. change (128 <= U (sub (regs d RSP) limit)).
  rewrite sub_unsigned. pose proof (U_range limit). pose proof (U_range (regs d RSP)).
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma cap_guard b n Q d limit :
  CapImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit) ->
  U limit + 128 <= U (regs d RSP) ->
  capRun b n Q (State (capLocals d limit) (capOffset b 23)) ->
  capRun b (5+n) Q (State d (checkAPC b)).
Proof.
  intros Image Read Room Next. rewrite <- cap_start.
  eapply (cap_step b _ _ _ _ _ _ (cap_op_0 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (cap_step b _ _ _ _ _ _ (cap_op_3 b)); [exact Image|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U limit).
  split; [exact Read|]. rewrite W_U, readReg64, writeReg64. cbn [All].
  eapply (cap_step b _ _ _ _ _ _ (cap_op_7 b)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp].
  change (capRun b (2+n) Q (State (capTested d limit) (capOffset b 13))).
  eapply (cap_step b _ _ _ _ _ _ (cap_op_13 b)); [exact Image|].
  cbn [interp]. rewrite (cap_enough d limit Room). cbn [All].
  eapply (cap_step b _ _ _ _ _ _ (cap_op_19 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. exact Next.
Qed.

Lemma cap_spill_image b d :
  CapImage b (dmem d) -> CapApart b (regs d RSP) -> CapImage b (dmem (capSpilled d)).
Proof.
  intros Image Apart i x Cell. cbn [capSpilled dmem setMem]. rewrite store_word_frame.
  - apply Image. exact Cell.
  - intros j J. apply Apart; [|exact J].
    change (i < List.length (map B checkACapBytes))%nat.
    apply nth_error_Some. rewrite Cell. discriminate.
Qed.
Lemma cap_rsp_zero d : addr d (slot RSP 0) = regs d RSP.
Proof.
  change (W (U (regs d RSP) + 0 + 0) = regs d RSP).
  rewrite !Z.add_0_r. apply W_U.
Qed.
Lemma cap_spill b n Q d :
  CapImage b (dmem d) ->
  (exists old, load 8 (dmem d) (regs d RSP) = Some old) ->
  capRun b n Q (State (capSpilled d) (capOffset b 27)) ->
  capRun b (Datatypes.S n) Q (State d (capOffset b 23)).
Proof.
  intros Image Owned Next.
  eapply (cap_step b _ _ _ _ _ _ (cap_op_23 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. rewrite cap_rsp_zero.
  apply writeMem_wp. split; [exact Owned|exact Next].
Qed.

Lemma cap_burn_call b d (Q : state -> Prop) :
  CapImage b (dmem d) -> 0 < U (regs d R14) ->
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  Q (State (callState (burned d) (afterCapCall b)) (capPC b)) ->
  capRun b 3 Q (State d (capOffset b 27)).
Proof.
  intros Image Fuel Owned Next.
  eapply (cap_step b _ _ _ _ _ _ (cap_op_27 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (capRun b 2 Q (State (burned d) (capOffset b 31))).
  eapply (cap_step b _ _ _ _ _ _ (cap_op_31 b)); [exact Image|].
  cbn [interp]. rewrite empty_carry.
  assert (NZ : (U (regs d R14) =? 0) = false) by (apply Z.eqb_neq; lia).
  rewrite NZ. cbn [All].
  eapply (cap_step b _ _ _ _ _ _ (cap_op_37 b)); [exact Image|].
  cbn [interp]. exact (call_write Q (burned d) (afterCapCall b) (capPC b) Owned Next).
Qed.

Theorem check_a_cap_path b d limit (Q : state -> Prop) :
  CapImage b (dmem d) -> CapInput b d limit ->
  Q (State (capState b d limit) (capPC b)) ->
  capRun b 9 Q (State d (checkAPC b)).
Proof.
  intros Image [Read Room Fuel Slot Apart Push] Next.
  eapply cap_guard with (n:=4%nat); [exact Image|exact Read|exact Room|].
  eapply cap_spill; [exact Image|exact Slot|].
  apply cap_burn_call.
  - apply cap_spill_image; [exact Image|exact Apart].
  - exact Fuel.
  - eapply (@ownership_load 8 (dmem d)); [apply store_ownership|exact Push].
  - exact Next.
Qed.

End X64CheckACapRun.
Print Assumptions X64CheckACapRun.check_a_cap_path.
