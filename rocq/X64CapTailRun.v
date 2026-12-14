(** The five final ca_f_cap_check guards at offsets [6453,6594),
    checker.s lines 47316-47335. The actual 141 bytes are split into two
    immediate comparison forms and two pool forms. The register and
    memory frame is the same as for the preceding 181 slot checks. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool
  Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  AguaL AguaLTable AguaLCompilerLeaf AguaLHeapView AguaLCheckLoadedCapacity
  AguaCheckerTable X64SetupStoreBytes X64CheckACapBytes X64LoadedCapCheck
  X64CapBodyGroups X64CapBodyBytes X64CapGroupRun.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames
  AguaLTable AguaLCompilerLeaf AguaLHeapView AguaLCheckLoadedCapacity
  X64SetupStoreBytes X64CheckACapBytes X64LoadedCapCheck
  X64CapBodyGroups X64CapBodyBytes X64CapGroupRun.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CapTailRun.

Definition minimumGuardBytes :=
  abortArgBytes ++ bodyMinimumBytes 2936 ++ bodyBelowBytes (-68586).
Definition nonzeroGuardBytes z rel :=
  abortArgBytes ++ bodyNonzeroBytes z ++ bodyEqualBytes rel.
Definition poolGuardBytes high rel :=
  abortArgBytes ++ limitBytes 1099511627776 ++
  operandBytes high false 1496 ++ branchBytes rel.
Definition capTailBytes :=
  minimumGuardBytes ++ nonzeroGuardBytes 2424 (-68607) ++
  nonzeroGuardBytes 2432 (-68628) ++ poolGuardBytes false (-68658) ++
  poolGuardBytes true (-68703).
Lemma cap_tail_size : List.length capTailBytes = 141%nat.
Proof. reflexivity. Qed.

Definition immediateGuard z value (width : nat) cc :=
  [(Mov64 (Reg RBX) (Imm 576),7%nat);
   (Cmp (Mem (slot R15 z)) (Imm value),width);
   (JumpIf cc "ca_abort",6%nat)].
Definition poolGuard high :=
  [(Mov64 (Reg RBX) (Imm 576),7%nat);
   (Mov64 (Reg RAX) (Imm 1099511627776),10%nat)] ++
  operandInstructions high false 1496 ++ [(JumpIf CBE "ca_abort",6%nat)].

Local Ltac consume_tail encoding :=
  cbn [List.app];
  match goal with
  | H : BytesAt ?m ?p ?xs |- Series ?b ?p ((?op,?width)::?rest) ?m =>
      eapply (series_slice b p m xs op width rest);
        [eapply encoding; eassumption|exact H|intro]
  end.

Lemma minimum_series b p m :
  W (U p + 24 + (-68586)) = abortPC b ->
  BytesAt m p minimumGuardBytes -> Series b p (immediateGuard 2936 256 11 CB) m.
Proof.
  intros Target Loaded. unfold immediateGuard.
  assert (Fit : signed32 2936) by (unfold signed32; lia).
  consume_tail reason_encoding. consume_tail minimum_encoding.
  eapply series_cons; [|constructor].
  eapply fetch_loaded with (xs:=bodyBelowBytes (-68586)); [|eassumption].
  apply below_encoding; [unfold signed32; lia|].
  rewrite offset_add, (offset_relative _ _ 6 _). exact Target.
Qed.

Lemma nonzero_series b p m z rel :
  signed32 z -> signed32 rel -> W (U p + 21 + rel) = abortPC b ->
  BytesAt m p (nonzeroGuardBytes z rel) -> Series b p (immediateGuard z 0 8 CE) m.
Proof.
  intros Fit Rel Target Loaded. unfold immediateGuard.
  consume_tail reason_encoding. consume_tail nonzero_encoding.
  eapply series_cons; [|constructor].
  eapply fetch_loaded with (xs:=bodyEqualBytes rel); [|eassumption].
  apply equal_encoding; [exact Rel|].
  rewrite offset_add, (offset_relative _ _ 6 _). exact Target.
Qed.

Lemma pool_series b p m (high : bool) rel :
  signed32 rel -> W (U p + (if high then 45 else 30) + rel) = abortPC b ->
  BytesAt m p (poolGuardBytes high rel) -> Series b p (poolGuard high) m.
Proof.
  intros Rel Target Loaded.
  assert (Disp : signed32 1496) by (unfold signed32; lia).
  assert (Limit : 0 <= 1099511627776 < wordModulus) by (unfold wordModulus; lia).
  destruct high; unfold poolGuard, operandInstructions; cbn [List.app] in Target |- *.
  all: consume_tail reason_encoding; consume_tail limit_encoding.
  - consume_tail tier_move_encoding. consume_tail tier_mask_encoding.
    consume_tail load_tier_encoding. consume_tail compare_rcx_encoding.
    eapply series_cons; [|constructor].
    eapply fetch_loaded with (xs:=branchBytes rel); [|eassumption].
    apply branch_encoding; [exact Rel|]. rewrite !offset_add, (offset_relative _ _ 6 _).
    exact Target.
  - consume_tail compare_low_encoding.
    eapply series_cons; [|constructor].
    eapply fetch_loaded with (xs:=branchBytes rel); [|eassumption].
    apply branch_encoding; [exact Rel|]. rewrite !offset_add, (offset_relative _ _ 6 _).
    exact Target.
Qed.

Lemma body_shift b i j : offset (bodyPC b i) j = bodyPC b (i+j).
Proof. unfold bodyPC. apply offset_add. Qed.

Lemma tail_target b i width rel :
  1825663 + Z.of_nat i + width + rel = 1763554 ->
  W (U (bodyPC b i) + width + rel) = abortPC b.
Proof. intro At. rewrite body_relative, At. reflexivity. Qed.

Lemma cap_tail_series b m :
  BytesAt m (bodyPC b 6453) capTailBytes ->
  Series b (bodyPC b 6453) (immediateGuard 2936 256 11 CB) m /\
  Series b (bodyPC b 6477) (immediateGuard 2424 0 8 CE) m /\
  Series b (bodyPC b 6498) (immediateGuard 2432 0 8 CE) m /\
  Series b (bodyPC b 6519) (poolGuard false) m /\
  Series b (bodyPC b 6549) (poolGuard true) m.
Proof.
  intro Loaded. unfold capTailBytes in Loaded.
  destruct (bytes_split _ _ _ _ Loaded) as [A Rest]. rewrite body_shift in Rest.
  destruct (bytes_split _ _ _ _ Rest) as [B More]. rewrite body_shift in More.
  destruct (bytes_split _ _ _ _ More) as [C Both]. rewrite body_shift in Both.
  destruct (bytes_split _ _ _ _ Both) as [D E]. rewrite body_shift in E.
  split; [|split; [|split; [|split]]].
  - apply minimum_series; [apply tail_target; vm_compute; reflexivity|exact A].
  - eapply nonzero_series with (rel:= -68607);
      [unfold signed32; lia|unfold signed32; lia|apply tail_target; vm_compute; reflexivity|exact B].
  - eapply nonzero_series with (rel:= -68628);
      [unfold signed32; lia|unfold signed32; lia|apply tail_target; vm_compute; reflexivity|exact C].
  - eapply pool_series with (rel:= -68658);
      [unfold signed32; lia|apply tail_target; vm_compute; reflexivity|exact D].
  - eapply pool_series with (rel:= -68703);
      [unfold signed32; lia|apply tail_target; vm_compute; reflexivity|exact E].
Qed.

(** Transport the actual descriptor values through register-only code,
    including the entry SUB that changes RSP before any length read. *)
Lemma tail_read_frame d e z :
  dmem e = dmem d -> regs e R15 = regs d R15 ->
  load 8 (dmem e) (descriptor e z) = load 8 (dmem d) (descriptor d z).
Proof.
  intros Mem Table. unfold descriptor, addr, slot. cbn [base index displacement].
  now rewrite Mem, Table.
Qed.

Lemma tail_reads_preserved d e :
  dmem e = dmem d -> regs e R15 = regs d R15 ->
  Forall (fun a => lengthRead d a (binaryLength a)) tails ->
  Forall (fun a => lengthRead e a (binaryLength a)) tails.
Proof.
  intros Mem Table Reads. apply Forall_forall. intros a Member.
  unfold lengthRead. rewrite (tail_read_frame d e _ Mem Table).
  exact (proj1 (Forall_forall _ _) Reads a Member).
Qed.

Lemma tail_offsets :
  AguaLTable.len64 checkerTable (AguaL.tier0 1) = 2936 /\
  AguaLTable.len64 checkerTable (AguaL.tier0 67) = 2424 /\
  AguaLTable.len64 checkerTable (AguaL.tier0 68) = 2432 /\
  AguaLTable.len64 checkerTable (AguaL.tier0 0) = 1496 /\
  AguaLTable.len64 checkerTable (AguaL.Tiered 0 true) = 1504.
Proof. vm_compute; repeat split; reflexivity. Qed.
Local Opaque checkerTable binaryLength.

Definition tailRead d z w := load 8 (dmem d) (descriptor d z) = Some (U w).
Lemma cap_tail_reads d :
  Forall (fun a => lengthRead d a (binaryLength a)) tails ->
  tailRead d 2936 (W 256) /\ tailRead d 2424 (W 4294967296) /\
  tailRead d 2432 (W 4294967296) /\ tailRead d 1496 (W 4294967296) /\
  tailRead d 1504 (W 4294967296).
Proof.
  unfold tails. rewrite !Forall_cons_iff. intros [A [B [C [D [E _]]]]].
  destruct tail_offsets as [O1 [O2 [O3 [O4 O5]]]].
  destruct final_lengths as [L1 [L2 [L3 [L4 L5]]]].
  unfold lengthRead in A, B, C, D, E.
  rewrite O1, L1 in A. rewrite O2, L2 in B. rewrite O3, L3 in C.
  rewrite O4, L4 in D. rewrite O5, L5 in E.
  exact (conj A (conj B (conj C (conj D E)))).
Qed.

Lemma preserve_tail_read d e z w :
  Preserved d e -> tailRead d z w -> tailRead e z w.
Proof.
  intros Frame Read. unfold tailRead.
  rewrite (tail_read_frame d e z (same_memory d e Frame)
    (same_registers d e Frame R15 ltac:(discriminate) ltac:(discriminate) ltac:(discriminate))).
  exact Read.
Qed.

Local Ltac next_op code :=
  let rest := fresh "remaining" in
  pose proof (series_tail _ _ _ _ _ _ code) as rest;
  eapply body_step; [exact (series_head _ _ _ _ _ _ code)|];
  clear code; rename rest into code; cbn [interp].

Local Ltac unchanged :=
  constructor; [reflexivity|reflexivity|];
  intros r A B C; cbn [setReg setFlags regs]; now repeat rewrite putReg_other by assumption.

Lemma finish_tail b p n Q d origin cc :
  Series b p [(JumpIf cc "ca_abort",6%nat)] (dmem d) ->
  test cc (status d) = false -> Preserved origin d ->
  (forall e, Preserved origin e -> bodyRun b n Q (State e (offset p 6))) ->
  bodyRun b (Datatypes.S n) Q (State d p).
Proof.
  intros Code Test Frame Next. next_op Code. rewrite Test. exact (Next d Frame).
Qed.

Lemma immediate_success b p n Q origin d z value width cc w :
  Preserved origin d -> Series b p (immediateGuard z value width cc) (dmem origin) ->
  tailRead origin z w -> test cc (subFlags w (W value) (sub w (W value))) = false ->
  (forall e, Preserved origin e -> bodyRun b n Q (State e (offset p (7+width+6)))) ->
  bodyRun b (3+n) Q (State d p).
Proof.
  intros Frame Code Read Test Next.
  rewrite <- (same_memory origin d Frame) in Code.
  pose proof (preserve_tail_read origin d z w Frame Read) as Current.
  unfold immediateGuard in Code. next_op Code. cbn [readOp]. rewrite writeReg64. cbn [All].
  next_op Code. cbn [readRM]. apply readMem_wp. exists (U w). split; [exact Current|].
  rewrite W_U. cbn [readOp All].
  eapply finish_tail with (origin:=origin); [exact Code|exact Test| |].
  - eapply preserve_trans; [exact Frame|unchanged].
  - intros e Keep. rewrite !offset_add. exact (Next e Keep).
Qed.

Lemma pool_success b p n Q origin d (high : bool) :
  Preserved origin d -> Series b p (poolGuard high) (dmem origin) ->
  tailRead origin (if high then 1504 else 1496) (W 4294967296) ->
  (forall e, Preserved origin e ->
    bodyRun b n Q (State e (offset p (if high then 45 else 30)))) ->
  bodyRun b ((if high then 7 else 4) + n)%nat Q (State d p).
Proof.
  intros Frame Code Read Next.
  rewrite <- (same_memory origin d Frame) in Code.
  pose proof (preserve_tail_read origin d _ _ Frame Read) as Current.
  destruct high.
  all: unfold poolGuard, operandInstructions in Code;
    cbn [List.app Nat.add] in Code, Current, Next |- *.
  all: next_op Code; cbn [readOp]; rewrite writeReg64; cbn [All].
  all: next_op Code; cbn [readOp]; rewrite writeReg64; cbn [All].
  1: next_op Code; cbn [readOp]; rewrite writeReg64; cbn [All].
  1: next_op Code; rewrite readReg64; cbn [readOp All]; intro af; rewrite writeReg64; cbn [All].
  1: next_op Code; cbn [readOp readRM]; apply readMem_wp; exists (U (W 4294967296));
    split; [rewrite scaled_tier by reflexivity; exact Current|rewrite W_U, writeReg64; cbn [All]].
  1: next_op Code; rewrite readReg64; cbn [readOp]; rewrite readReg64; cbn [All].
  2: next_op Code; rewrite readReg64; cbn [readOp readRM]; apply readMem_wp;
    exists (U (W 4294967296)); split; [exact Current|rewrite W_U; cbn [All]].
  all: eapply finish_tail with (origin:=origin);
    [exact Code| |eapply preserve_trans; [exact Frame|unchanged]|].
  all: try (change (test CBE (subFlags (W 1099511627776) (W 4294967296)
      (sub (W 1099511627776) (W 4294967296))) = false);
    rewrite cbe_compare; reflexivity).
  all: intros e Keep; rewrite !offset_add; exact (Next e Keep).
Qed.

Theorem cap_tail_success b n Q d :
  BytesAt (dmem d) (bodyPC b 6453) capTailBytes ->
  Forall (fun a => lengthRead d a (binaryLength a)) tails ->
  (forall e, Preserved d e -> bodyRun b n Q (State e (bodyPC b 6594))) ->
  bodyRun b (20+n) Q (State d (bodyPC b 6453)).
Proof.
  intros Loaded Reads Next.
  destruct (cap_tail_series b _ Loaded) as [S1 [S2 [S3 [S4 S5]]]].
  destruct (cap_tail_reads d Reads) as [R1 [R2 [R3 [R4 R5]]]].
  assert (Self : Preserved d d) by (constructor; reflexivity).
  eapply (immediate_success b _ (17+n)%nat Q d d 2936 256 11 CB (W 256));
    [exact Self|exact S1|exact R1|rewrite cmp_unsigned_below; reflexivity|].
  intros e F1. rewrite body_shift.
  eapply (immediate_success b _ (14+n)%nat Q d e 2424 0 8 CE (W 4294967296));
    [exact F1|exact S2|exact R2|cbn [test]; rewrite sub_zero_equal; reflexivity|].
  intros f F2. rewrite body_shift.
  eapply (immediate_success b _ (11+n)%nat Q d f 2432 0 8 CE (W 4294967296));
    [exact F2|exact S3|exact R3|cbn [test]; rewrite sub_zero_equal; reflexivity|].
  intros g F3. rewrite body_shift.
  eapply (pool_success b _ (7+n)%nat Q d g false); [exact F3|exact S4|exact R4|].
  intros h F4. rewrite body_shift.
  eapply (pool_success b _ n Q d h true); [exact F4|exact S5|exact R5|].
  intros i F5. rewrite body_shift. exact (Next i F5).
Qed.

End X64CapTailRun.
Print Assumptions X64CapTailRun.cap_tail_success.
