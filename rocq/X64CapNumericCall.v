(** Nine simultaneous instructions, including stack and fuel guards,
    the actual argument spill and CALL. The spill must preserve the
    remaining code and the ownership used by the next write. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64MemoryOwnership X64CallHoare X64CompilerBin X64SetupStoreBytes X64CheckerCallBytes
  X64CheckModeBytes X64CheckModeRun X64CheckModeEntry X64CheckACapBytes X64CheckACapRun
  X64CheckACapInput X64DecodeChecker X64SizedImage X64ExecutionBound X64GuardNumericBytes
  X64StoreNumericBytes X64StoreNumericSplit X64MatchedSegment
  AguaLCompilerLeaf AguaLCompilerFuel AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64MemoryOwnership X64CallHoare X64CompilerBin X64SetupStoreBytes X64CheckerCallBytes
  X64CheckModeBytes X64CheckModeRun X64CheckModeEntry X64CheckACapBytes X64CheckACapRun
  X64CheckACapInput X64DecodeChecker X64SizedImage X64ExecutionBound X64GuardNumericBytes
  X64StoreNumericBytes X64StoreNumericSplit X64MatchedSegment
  AguaLCompilerLeaf AguaLCompilerFuel AguaLPhysicalLayout.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CapNumericCall.

Definition capTick b s := execute (capExecutable b (dmem (machine s))) s.
Definition CapPath b := Lockstep (capTick b) b.
Definition cap_post_bits b := drive_post (capTick b) (capRun b)
  (fun _ _ H => H) (fun _ _ _ H => H).

Lemma cap_pair_step b n Q d i width op :
  CapEncoding b i width op -> CapFits b -> (i < 42)%nat -> CapImage b (dmem d) ->
  decodeAt (capLabels b) (targetName op) (capOffset b i) (capPiece i width) = Some (op,width) ->
  Fixed (EffectAt (capLabels b) (capOffset b i) (capOffset b (i+width)) op d) ->
  All (CapPath b n Q)
    (interp (capLabels b) (capOffset b (i+width)) op d
      (fun t => Done (State t (capOffset b (i+width)))) (fun a t => Done (State t a))) ->
  CapPath b (Datatypes.S n) Q (State d (capOffset b i)).
Proof.
  intros Encoding [Lo Hi] I Image Full Stable Next.
  pose proof (cap_fetch b _ i width op Encoding Image) as Fetch.
  destruct Encoding as [Size [Width Decode]].
  eapply locked_step with (next := capOffset b (i+width)) (op := op)
    (symbols := capLabels b) (width := width) (xs := capPiece i width);
    [|exact (subpiece_loaded _ _ _ i width Image)|exact Size|lia| |
     exact Full| |exact Stable|exact Next].
  - unfold InText. rewrite cap_address, U_W, Z.mod_small by lia. lia.
  - unfold capOffset. apply offset_add.
  - unfold capTick, execute, capExecutable. cbn [fetch machine pc].
    rewrite Fetch. reflexivity.
Qed.

Lemma cap_decode_13 b :
  decodeAt (capLabels b) (targetName (JumpIf CB "ca_exhausted"))
    (capOffset b 13) (capPiece 13 6) = Some (JumpIf CB "ca_exhausted",6%nat).
Proof.
  change ((if eqb (add (offset (capOffset b 13) 6) (W (-80888))) (exhaustedPC b)
    then Some (JumpIf CB "ca_exhausted",6%nat) else None) =
    Some (JumpIf CB "ca_exhausted",6%nat)).
  rewrite relative_address, cap_relative.
  change ((if eqb (exhaustedPC b) (exhaustedPC b)
    then Some (JumpIf CB "ca_exhausted",6%nat) else None) =
    Some (JumpIf CB "ca_exhausted",6%nat)).
  now rewrite eqb_refl.
Qed.

Lemma cap_decode_31 b :
  decodeAt (capLabels b) (targetName (JumpIf CB "ca_exhausted"))
    (capOffset b 31) (capPiece 31 6) = Some (JumpIf CB "ca_exhausted",6%nat).
Proof.
  change ((if eqb (add (offset (capOffset b 31) 6) (W (-80906))) (exhaustedPC b)
    then Some (JumpIf CB "ca_exhausted",6%nat) else None) =
    Some (JumpIf CB "ca_exhausted",6%nat)).
  rewrite relative_address, cap_relative.
  change ((if eqb (exhaustedPC b) (exhaustedPC b)
    then Some (JumpIf CB "ca_exhausted",6%nat) else None) =
    Some (JumpIf CB "ca_exhausted",6%nat)).
  now rewrite eqb_refl.
Qed.

Lemma cap_decode_37 b :
  decodeAt (capLabels b) (targetName (Call "ca_f_cap_check"))
    (capOffset b 37) (capPiece 37 5) = Some (Call "ca_f_cap_check",5%nat).
Proof.
  change ((if eqb (add (offset (capOffset b 37) 5) (W (-18786))) (capPC b)
    then Some (Call "ca_f_cap_check",5%nat) else None) =
    Some (Call "ca_f_cap_check",5%nat)).
  rewrite relative_address, cap_relative.
  change ((if eqb (capPC b) (capPC b)
    then Some (Call "ca_f_cap_check",5%nat) else None) =
    Some (Call "ca_f_cap_check",5%nat)).
  now rewrite eqb_refl.
Qed.

Lemma paired_cap_guard b n Q d limit :
  CapFits b -> CapImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit) ->
  U limit + 128 <= U (regs d RSP) ->
  CapPath b n Q (State (capLocals d limit) (capOffset b 23)) ->
  CapPath b (5+n) Q (State d (checkAPC b)).
Proof.
  intros Fits Image Read Room Next. rewrite <- cap_start.
  eapply (cap_pair_step b _ _ _ _ _ _ (cap_op_0 b));
    [exact Fits|lia|exact Image|reflexivity|exact I|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (cap_pair_step b _ _ _ _ _ _ (cap_op_3 b));
    [exact Fits|lia|exact Image|reflexivity|unfold EffectAt; cbn [interp readOp readRM]; apply stable_read; intro v; exact I|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U limit).
  split; [exact Read|]. rewrite W_U, readReg64, writeReg64. cbn [All].
  eapply (cap_pair_step b _ _ _ _ _ _ (cap_op_7 b));
    [exact Fits|lia|exact Image|reflexivity|exact I|].
  cbn [interp]. rewrite readReg64. cbn [readOp].
  change (CapPath b (2+n) Q (State (capTested d limit) (capOffset b 13))).
  eapply (cap_pair_step b _ _ _ _ _ _ (cap_op_13 b));
    [exact Fits|lia|exact Image|exact (cap_decode_13 b)|apply stable_branch|].
  cbn [interp]. rewrite (cap_enough d limit Room). cbn [All].
  eapply (cap_pair_step b _ _ _ _ _ _ (cap_op_19 b));
    [exact Fits|lia|exact Image|reflexivity|exact I|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. exact Next.
Qed.

Lemma paired_cap_spill b n Q d :
  CapFits b -> CapImage b (dmem d) ->
  (exists old, load 8 (dmem d) (regs d RSP) = Some old) ->
  CapPath b n Q (State (capSpilled d) (capOffset b 27)) ->
  CapPath b (Datatypes.S n) Q (State d (capOffset b 23)).
Proof.
  intros Fits Image Owned Next.
  eapply (cap_pair_step b _ _ _ _ _ _ (cap_op_23 b));
    [exact Fits|lia|exact Image|reflexivity|unfold EffectAt; cbn [interp readOp readRM writeRM]; apply stable_write|].
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. rewrite cap_rsp_zero.
  apply writeMem_wp. split; [exact Owned|exact Next].
Qed.

Lemma paired_cap_burn_call b d (Q : state -> Prop) :
  CapFits b -> CapImage b (dmem d) -> 0 < U (regs d R14) ->
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  Q (State (callState (burned d) (afterCapCall b)) (capPC b)) ->
  CapPath b 3 Q (State d (capOffset b 27)).
Proof.
  intros Fits Image Fuel Owned Next.
  eapply (cap_pair_step b _ _ _ _ _ _ (cap_op_27 b));
    [exact Fits|lia|exact Image|reflexivity|exact I|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (CapPath b 2 Q (State (burned d) (capOffset b 31))).
  eapply (cap_pair_step b _ _ _ _ _ _ (cap_op_31 b));
    [exact Fits|lia|exact Image|exact (cap_decode_31 b)|apply stable_branch|].
  cbn [interp]. rewrite empty_carry.
  assert (NZ : (U (regs d R14) =? 0) = false) by (apply Z.eqb_neq; lia).
  rewrite NZ. cbn [All].
  eapply (cap_pair_step b _ _ _ _ _ _ (cap_op_37 b));
    [exact Fits|lia|exact Image|exact (cap_decode_37 b)|unfold EffectAt; cbn [interp]; apply stable_write|].
  cbn [interp]. exact (call_write Q (burned d) (afterCapCall b) (capPC b) Owned Next).
Qed.

Theorem matched_cap_path b d limit (Q : state -> Prop) :
  CapFits b -> CapImage b (dmem d) -> CapInput b d limit ->
  Q (State (capState b d limit) (capPC b)) ->
  CapPath b 9 Q (State d (checkAPC b)).
Proof.
  intros Fits Image [Read Room Fuel Slot Apart Push] Next.
  eapply paired_cap_guard with (n:=4%nat); [exact Fits|exact Image|exact Read|exact Room|].
  eapply paired_cap_spill; [exact Fits|exact Image|exact Slot|].
  apply paired_cap_burn_call; [exact Fits| | | |].
  - apply cap_spill_image; [exact Image|exact Apart].
  - exact Fuel.
  - eapply (@ownership_load 8 (dmem d)); [apply store_ownership|exact Push].
  - exact Next.
Qed.

Theorem matched_cap_call b G sp ready m before initial :
  CapFits b -> LayoutOk G -> AtCheckA b G sp ready m before initial ->
  CapImage b (dmem (machine initial)) -> CapOffStack b G ->
  CapPath b 9 (AtCapCheck b G m (machine initial)) initial.
Proof.
  intros Fits Layout Entry Image Outside.
  destruct (cap_inputs b G sp ready m before initial Layout Entry Outside)
    as [Input [Bounds Room]].
  pose proof (cap_handoff b G sp ready m before initial Layout Entry Bounds Room) as Post.
  pose proof (mode3_target _ _ _ _ (branch_execution b G sp ready m before initial Entry)) as PC.
  destruct initial as [d here]. cbn [pc] in PC. subst here.
  exact (matched_cap_path b d (address (stackLow G)) (AtCapCheck b G m d) Fits Image Input Post).
Qed.

End X64CapNumericCall.
