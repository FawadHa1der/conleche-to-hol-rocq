(** Lockstep from the counter test through the following CALL.
    Induction on the length of the common prefix consumes one concrete
    input byte, one descriptor byte and one native fuel unit per cycle.
    On a disagreement the CMP/JNE path ends before the index increment. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryOwnership
  X64CallHoare X64CheckerCallBytes X64CheckAPinBytes X64CheckAPinStart
  X64PinLoopFrame X64PinReads X64PinLoopHead X64PinLoopExit X64PinLoopRun
  X64PinNumericBytes AguaLCompilerLeaf AguaLCompilerFuel AguaLPhysicalLayout
  AguaLPhysicalCallPush AguaLCheckLoadedCapacity AguaLCheckLoadedPins
  AguaCheckerTable AguaCheckerInlinedData.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryOwnership
  X64CallHoare X64CheckerCallBytes X64CheckAPinBytes X64CheckAPinStart
  X64PinLoopFrame X64PinReads X64PinLoopHead X64PinLoopExit X64PinLoopRun
  X64PinNumericBytes AguaLCompilerLeaf AguaLCompilerFuel AguaLPhysicalLayout
  AguaLPhysicalCallPush AguaLCheckLoadedCapacity AguaLCheckLoadedPins.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64PinNumericLoop.
Local Opaque loaded checkerTable AguaCheckerInlinedData0001.

Theorem paired_pin_loop_head b G input pins d i x y n (Q : state -> Prop) :
  PinFits b -> layoutTable G = checkerTable ->
  Z.of_nat (List.length pins) < wordModulus ->
  (21375 <= List.length pins)%nat -> (i < 21375)%nat ->
  nth_error pins i = Some x -> nth_error AguaCheckerInlinedData0001 i = Some y ->
  LoopFrame G (loaded input pins) d i -> PinImage b (dmem d) ->
  (forall t, PinKeeps d t -> LoopFrame G (loaded input pins) t i -> PinImage b (dmem t) ->
    PinPath b n Q (State t (if Z.eqb (UB x) (UB y) then pinOffset b 135 else pinErrorPC b))) ->
  PinPath b (13+n) Q (State d (pinOffset b 61)).
Proof.
  intros Fits Table Size Long Inside Input ROM Frame Image Next.
  pose proof (Nat.lt_le_trans _ _ _ Inside Long) as Below.
  apply Nat2Z.inj_lt in Below. clear Long.
  apply pin_iteration_bound in Inside.
  assert (IndexValue : U (address i) = Z.of_nat i) by (apply address_value; lia).
  pose proof (loop_index G _ d i Frame) as Index.

  (* i < 21375, so the exit JAE falls through. *)
  eapply (pin_pair_step b _ _ d _ _ _ (pin_code_61 b)); [exact Fits|exact Image|].
  cbn [interp readRM]. apply readMem_wp. exists (Z.of_nat i).
  split; [rewrite pin_sp40; exact Index|cbn [readOp All]].
  eapply (pin_pair_step b _ _ (pinCompared d i) _ _ _ (pin_code_70 b)); [exact Fits|exact Image|].
  cbn [interp]. rewrite (pin_loop_test d i Inside). cbn [All].

  (* Reload the index and compare with the runtime pins length. *)
  eapply (pin_pair_step b _ _ _ _ _ _ (pin_code_72 b)); [exact Fits|exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (Z.of_nat i).
  split; [rewrite pin_sp40; exact Index|rewrite writeReg64; cbn [All]].
  pose (d1 := setReg (pinCompared d i) RAX (address i)).
  eapply (pin_pair_step b _ _ d1 _ _ _ (pin_code_77 b)); [exact Fits|exact Image|].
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
  eapply (pin_pair_step b _ _ d2 _ _ _ (pin_code_84 b)); [exact Fits|exact Image|].
  cbn [interp]. rewrite Safe. cbn [All].

  (* MOV loads the descriptor pointer. MOVZX loads pins[i] into RAX. *)
  eapply (pin_pair_step b _ _ d2 _ _ _ (pin_code_90 b)); [exact Fits|exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (pinBase G)). split.
  { exact (loop_base G input pins d i d2 Table Frame eq_refl eq_refl). }
  rewrite W_U, writeReg64. cbn [All].
  pose (d3 := setReg d2 RCX (pinBase G)).
  eapply (pin_pair_step b _ _ d3 _ _ _ (pin_code_94 b)); [exact Fits|exact Image|].
  cbn [interp]. apply readMem_wp. exists (UB x). split.
  { exact (loop_pin G input pins d i d3 x Table Frame eq_refl eq_refl IndexValue Input). }
  cbn [All].

  (* Check the ROM index before reading the byte at R15 + 21507 + i. *)
  eapply (pin_pair_step b _ _ _ _ _ _ (pin_code_99 b)); [exact Fits|exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (Z.of_nat i).
  split; [rewrite pin_sp40; exact Index|rewrite writeReg64; cbn [All]].
  pose (d4 := setReg (setReg d3 RAX (W (UB x))) RCX (address i)).
  eapply (pin_pair_step b _ _ d4 _ _ _ (pin_code_104 b)); [exact Fits|exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp All].
  eapply (pin_pair_step b _ _ (pinCompared d4 i) _ _ _ (pin_code_111 b)); [exact Fits|exact Image|].
  cbn [interp]. rewrite (pin_loop_test d4 i Inside). cbn [All].
  pose (d5 := pinCompared d4 i).
  eapply (pin_pair_step b _ _ d5 _ _ _ (pin_code_117 b)); [exact Fits|exact Image|].
  cbn [interp]. apply readMem_wp. exists (UB y). split.
  { exact (loop_rom G input pins d i d5 y Table Frame eq_refl eq_refl IndexValue ROM). }
  cbn [All].

  (* CMP/JNE branches on exactly the two bytes just read. *)
  pose (d6 := setReg d5 RCX (W (UB y))).
  eapply (pin_pair_step b _ _ d6 _ _ _ (pin_code_126 b)); [exact Fits|exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64. cbn [All].
  pose (t := setFlags d6 (subFlags (W (UB x)) (W (UB y)) (sub (W (UB x)) (W (UB y))))).
  assert (Choice : test CNE (status t) = negb (Z.eqb (UB x) (UB y)))
    by exact (pin_byte_test x y).
  assert (Keep : LoopFrame G (loaded input pins) t i).
  { apply (pin_loop_transport G _ d t i Frame); reflexivity. }
  assert (Stable : PinKeeps d t) by (split; reflexivity).
  specialize (Next t Stable Keep Image).
  eapply (pin_pair_step b _ _ t _ _ _ (pin_code_129 b)); [exact Fits|exact Image|].
  cbn [interp]. rewrite Choice. destruct (Z.eqb (UB x) (UB y)); exact Next.
Qed.

Lemma paired_pin_counter_add b d i n Q :
  PinFits b -> PinImage b (dmem d) ->
  load 8 (dmem d) (offset (regs d RSP) 40) = Some (Z.of_nat i) ->
  PinPath b n Q (State (pinIncrement d i) (pinOffset b 141)) ->
  PinPath b (Datatypes.S n) Q (State d (pinOffset b 135)).
Proof.
  intros Fits Image Read Next.
  eapply (pin_pair_step b _ _ d _ _ _ (pin_code_135 b)); [exact Fits|exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (Z.of_nat i). split.
  - rewrite pin_sp40. exact Read.
  - cbn [writeRM]. rewrite pin_sp40. apply writeMem_wp. split.
    + exists (Z.of_nat i). exact Read.
    + exact Next.
Qed.

Lemma paired_pin_burn_back b d n Q :
  PinFits b -> 0 < U (regs d R14) -> PinImage b (dmem d) ->
  PinPath b n Q (State (burned d) (pinOffset b 61)) ->
  PinPath b (3+n) Q (State d (pinOffset b 141)).
Proof.
  intros Fits Fuel Image Next.
  eapply (pin_pair_step b _ _ d _ _ _ (pin_code_141 b)); [exact Fits|exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (PinPath b (2+n) Q (State (burned d) (pinOffset b 145))).
  eapply (pin_pair_step b _ _ _ _ _ _ (pin_code_145 b)); [exact Fits|exact Image|].
  cbn [interp]. rewrite empty_carry.
  assert (NZ : (U (regs d R14) =? 0) = false) by (apply Z.eqb_neq; lia).
  rewrite NZ. cbn [All].
  eapply (pin_pair_step b _ _ _ _ _ _ (pin_code_151 b)); [exact Fits|exact Image|exact Next].
Qed.

Theorem paired_pin_loop_next b G m d i n Q :
  PinFits b -> LayoutOk G -> PinOffStack b G -> (i < 21375)%nat ->
  LoopFrame G m d i -> PinImage b (dmem d) ->
  (forall t, PinKeeps d t -> LoopFrame G m t (Datatypes.S i) -> PinImage b (dmem t) ->
    PinPath b n Q (State t (pinOffset b 61))) ->
  PinPath b (4+n) Q (State d (pinOffset b 135)).
Proof.
  intros Fits Layout Apart Inside Frame Image Next.
  destruct (pin_loop_increment b G m d i Layout Apart Inside Frame Image)
    as [After Code].
  apply (paired_pin_counter_add b d i (3+n)%nat Q Fits Image (loop_index G m d i Frame)).
  apply (paired_pin_burn_back b (pinIncrement d i) n Q).
  - exact Fits.
  - exact (pin_increment_fuel G m d i Inside Frame).
  - rewrite burned_memory in Code. exact Code.
  - exact (Next _ (increment_keeps d i) After Code).
Qed.

Lemma paired_final_compare b d n Q :
  PinFits b -> load 8 (dmem d) (offset (regs d RSP) 40) = Some 21375 ->
  PinImage b (dmem d) ->
  PinPath b n Q (State (finalTest d) (pinOffset b 153)) ->
  PinPath b (2+n) Q (State d (pinOffset b 61)).
Proof.
  intros Fits Index Image Next.
  eapply (pin_pair_step b _ _ d _ _ _ (pin_code_61 b)); [exact Fits|exact Image|].
  cbn [interp readRM]. apply readMem_wp. exists 21375. split.
  - rewrite pin_sp40. exact Index.
  - cbn [readOp All].
    eapply (pin_pair_step b _ _ (finalTest d) _ _ _ (pin_code_70 b)); [exact Fits|exact Image|].
    cbn [interp]. unfold finalTest at 1.
    cbn [status setFlags]. rewrite cmp_unsigned_above_equal, Z.ltb_irrefl.
    exact Next.
Qed.

Lemma paired_pin_final_call b d (Q:state -> Prop) :
  PinFits b -> PinImage b (dmem d) -> 0 < U (regs d R14) ->
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  Q (State (callState (burned d) (afterPresizeCall b)) (presizePC b)) ->
  PinPath b 3 Q (State d (pinOffset b 162)).
Proof.
  intros Fits Image Fuel Owned Next.
  eapply (pin_pair_step b _ _ d _ _ _ (pin_code_162 b)); [exact Fits|exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (PinPath b 2 Q (State (burned d) (pinOffset b 166))).
  eapply (pin_pair_step b _ _ _ _ _ _ (pin_code_166 b)); [exact Fits|exact Image|].
  cbn [interp]. rewrite empty_carry.
  assert (NZ : (U (regs d R14) =? 0) = false) by (apply Z.eqb_neq; lia).
  rewrite NZ. cbn [All].
  eapply (pin_pair_step b _ _ _ _ _ _ (pin_code_172 b)); [exact Fits|exact Image|].
  cbn [interp]. exact (call_write Q (burned d) (afterPresizeCall b) (presizePC b) Owned Next).
Qed.

Theorem paired_pin_loop_exit b G m origin d i :
  PinFits b -> LayoutOk G -> PinOffStack b G -> Z.of_nat i = 21375 ->
  PinKeeps origin d -> LoopFrame G m d i -> PinImage b (dmem d) ->
  PinPath b 6 (ReachedPresize b G m origin) (State d (pinOffset b 61)).
Proof.
  intros Fits Layout Apart EndIndex Kept Frame Image.
  pose proof (loop_index G m d i Frame) as Index. rewrite EndIndex in Index.
  pose proof (loop_remaining G m d i Frame) as Fuel. rewrite EndIndex in Fuel.
  assert (Final : LoopFrame G m (finalTest d) i).
  { exact (pin_loop_transport G m d (finalTest d) i Frame eq_refl eq_refl eq_refl eq_refl). }
  destruct (pin_loop_store b G m (finalTest d) i 16 (W 0) Layout Apart Final Image ltac:(lia))
    as [Memory Bytes].
  apply (paired_final_compare b d 4 (ReachedPresize b G m origin) Fits Index Image).
  eapply (pin_pair_step b _ _ (finalTest d) _ _ _ (pin_code_153 b)); [exact Fits|exact Image|].
  cbn [interp readOp writeRM]. rewrite pin_sp16. apply writeMem_wp. split.
  - exact (pin_loop_owned G m (finalTest d) i 16 Layout Final ltac:(lia)).
  - apply (paired_pin_final_call b (pinSpill d) (ReachedPresize b G m origin) Fits).
    + exact Bytes.
    + change (0 < U (regs d R14)). lia.
    + exact (@call_owned G m (pinSpill d) 7 Layout Memory
        (loop_bounds _ _ _ _ Frame) (loop_room _ _ _ _ Frame)).
    + split; [|exists d; exact (conj Kept eq_refl)].
      exact (presize_post b G m (pinSpill d) Layout (loop_bounds _ _ _ _ Frame)
        (loop_room _ _ _ _ Frame) Memory (loop_table _ _ _ _ Frame) Fuel).
Qed.

Lemma paired_pin_walk b G input pins i k n Q d :
  PinFits b -> LayoutOk G -> layoutTable G = checkerTable -> PinOffStack b G ->
  Z.of_nat (List.length pins) < wordModulus -> (21375 <= List.length pins)%nat ->
  (i+k <= 21375)%nat -> Matches pins AguaCheckerInlinedData0001 (i+k) ->
  LoopFrame G (loaded input pins) d i -> PinImage b (dmem d) ->
  (forall t, PinKeeps d t -> LoopFrame G (loaded input pins) t (i+k) -> PinImage b (dmem t) ->
    PinPath b n Q (State t (pinOffset b 61))) ->
  PinPath b (k*17+n) Q (State d (pinOffset b 61)).
Proof.
  intros Fits Layout Table Apart Fit Long. revert d i.
  induction k as [|k IH]; intros d i Bound Same Frame Image Next.
  - rewrite Nat.add_0_r in Next. exact (Next d (keeps_refl d) Frame Image).
  - destruct (Same i ltac:(lia)) as [x [Pin Rom]].
    replace (Datatypes.S k * 17 + n)%nat with (13+(4+(k*17+n)))%nat by lia.
    apply (paired_pin_loop_head b G input pins d i x x (4+(k*17+n))%nat Q Fits Table Fit Long
      ltac:(lia) Pin Rom Frame Image).
    intros t Dt Keep Bytes. rewrite Z.eqb_refl.
    apply (paired_pin_loop_next b G (loaded input pins) t i (k*17+n)%nat Q Fits Layout Apart
      ltac:(lia) Keep Bytes).
    intros u Tu Step Code. eapply (IH u (Datatypes.S i)); [lia| |exact Step|exact Code|].
    + now replace (Datatypes.S i+k)%nat with (i+Datatypes.S k)%nat by lia.
    + replace (Datatypes.S i+k)%nat with (i+Datatypes.S k)%nat by lia.
      intros v Uv. apply Next. exact (keeps_trans d u v (keeps_trans d t u Dt Tu) Uv).
Qed.

Theorem paired_pin_match b G input pins extra d :
  PinFits b -> LayoutOk G -> layoutTable G = checkerTable -> PinOffStack b G ->
  Z.of_nat (List.length pins) < wordModulus -> pins = AguaCheckerInlinedData0001 ++ extra ->
  LoopFrame G (loaded input pins) d 0 -> PinImage b (dmem d) ->
  PinPath b loopSteps (ReachedPresize b G (loaded input pins) d) (State d (pinOffset b 61)).
Proof.
  intros Fits Layout Table Apart Fit Equal Frame Bytes.
  pose proof pin_rom_size as Size.
  apply (paired_pin_walk b G input pins 0 (List.length AguaCheckerInlinedData0001) 6
    (ReachedPresize b G (loaded input pins) d) d Fits Layout Table Apart Fit).
  - rewrite Equal, List.length_app, pin_length_nat. apply Nat.le_add_r.
  - rewrite pin_length_nat. apply Nat.le_refl.
  - rewrite Equal. apply matched_app.
  - exact Frame.
  - exact Bytes.
  - intros t Dt Keep Image.
    exact (paired_pin_loop_exit b G (loaded input pins) d t _ Fits Layout Apart Size Dt Keep Image).
Qed.

Theorem paired_pin_mismatch b G input pins j d :
  PinFits b -> LayoutOk G -> layoutTable G = checkerTable -> PinOffStack b G ->
  Z.of_nat (List.length pins) < wordModulus -> (21375 <= List.length pins)%nat ->
  (j < List.length AguaCheckerInlinedData0001)%nat -> Mismatch pins AguaCheckerInlinedData0001 j ->
  LoopFrame G (loaded input pins) d 0 -> PinImage b (dmem d) ->
  PinPath b (j*17+13) (PinFailed b G (loaded input pins) j) (State d (pinOffset b 61)).
Proof.
  intros Fits Layout Table Apart Fit Long Index [Same [x [y [Pin [Rom Diff]]]]] Frame Bytes.
  rewrite pin_length_nat in Index.
  apply (paired_pin_walk b G input pins 0 j 13 (PinFailed b G (loaded input pins) j)
    d Fits Layout Table Apart Fit Long ltac:(lia) Same Frame Bytes).
  intros t _ Keep Image.
  apply (paired_pin_loop_head b G input pins t j x y 0 (PinFailed b G (loaded input pins) j)
    Fits Table Fit Long ltac:(lia) Pin Rom Keep Image).
  intros u _ After Code. rewrite (proj2 (Z.eqb_neq _ _) Diff).
  exact (conj eq_refl (conj After Code)).
Qed.

End X64PinNumericLoop.
