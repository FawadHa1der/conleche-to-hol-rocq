(** Run one loaded cap_check group. The JBE decision is the very same
    Boolean as the generated capacity test, including unsigned wrapping
    subtraction. Both choices of the undefined AF after AND are covered. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool
  Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  AguaLCompilerLeaf AguaLHeapView AguaLCapacityWords X64CapBodyGroups X64CapBodyBytes.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames
  AguaLCompilerLeaf AguaLHeapView AguaLCapacityWords X64CapBodyGroups X64CapBodyBytes.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CapGroupRun.

Record Preserved (d e : data) : Prop := {
  same_memory : dmem e = dmem d;
  same_vectors : zmms e = zmms d;
  same_registers : forall r, r <> RAX -> r <> RBX -> r <> RCX -> regs e r = regs d r
}.

Lemma preserve_trans d e h : Preserved d e -> Preserved e h -> Preserved d h.
Proof.
  intros [M V R] [M' V' R']. constructor.
  - now rewrite M'.
  - now rewrite V'.
  - intros r A B C. now rewrite R', R by assumption.
Qed.

Lemma cbe_compare x y :
  test CBE (subFlags x y (sub x y)) = (U x <=? U y).
Proof.
  cbn [test]. rewrite sub_carry_unsigned, sub_zero_equal.
  destruct (U x <? U y) eqn:Less.
  - apply Z.ltb_lt in Less. symmetry. apply Z.leb_le. lia.
  - apply Z.ltb_ge in Less. cbn [orb]. apply Bool.eq_true_iff_eq.
    rewrite Z.eqb_eq, Z.leb_le. lia.
Qed.

Lemma scaled_tier d z : regs d RCX = W 1 ->
  addr d (Addr R15 (Some (RCX,Sc8)) z) = descriptor d (z + 8).
Proof.
  intro Index. unfold descriptor, addr, slot. cbn [base index displacement scaleZ].
  rewrite Index. change (U (W 1)) with 1. f_equal. ring.
Qed.

Definition operandValue (cons : bool) w := if cons then sub w (W 18) else w.
Definition guardFlags g w :=
  let x := W (groupLimit g) in
  let y := operandValue (subtract18 g) w in subFlags x y (sub x y).

Lemma guard_decision g w :
  test CBE (guardFlags g w) = capacityWordTest (subtract18 g) w.
Proof.
  unfold guardFlags. rewrite cbe_compare. unfold groupLimit, operandValue.
  destruct (subtract18 g).
  - exact (f_equal (fun x => x <=? U (sub w (W 18))) capacity_lo_unsigned).
  - exact (f_equal (fun x => x <=? U w) capacity_high_unsigned).
Qed.

(** All instruction fetches are genuine current-memory equations. Only
    register and flag updates occur within a group. *)
Local Ltac advance code :=
  let tail := fresh "tail" in
  pose proof (series_tail _ _ _ _ _ _ code) as tail;
  eapply body_step; [exact (series_head _ _ _ _ _ _ code)|];
  clear code; rename tail into code; cbn [interp].

Local Ltac preserve_registers :=
  constructor; [reflexivity|reflexivity|];
  intros r A B C; cbn [setReg setFlags regs]; now repeat rewrite putReg_other by assumption.

Lemma finish_group b p n Q d origin g w :
  Series b p [(JumpIf CBE "ca_abort",6%nat)] (dmem d) ->
  status d = guardFlags g w ->
  capacityWordTest (subtract18 g) w = false -> Preserved origin d ->
  (forall e, Preserved origin e -> bodyRun b n Q (State e (offset p 6))) ->
  bodyRun b (Datatypes.S n) Q (State d p).
Proof.
  intros Code Flags Pass Frame Next. advance Code.
  rewrite Flags, guard_decision, Pass. exact (Next d Frame).
Qed.

Definition groupRead d g w :=
  load 8 (dmem d) (descriptor d (disp32 g + if highTier g then 8 else 0)) = Some (U w).

Lemma group_success b p n Q d g w :
  Series b p (groupInstructions g) (dmem d) -> groupRead d g w ->
  capacityWordTest (subtract18 g) w = false ->
  (forall e, Preserved d e -> bodyRun b n Q (State e (offset p (groupWidth g)))) ->
  bodyRun b (groupSteps g + n) Q (State d p).
Proof.
  intros Code Read Pass Next.
  destruct g as [high cons disp rel]. destruct high, cons.
  all: unfold groupInstructions, operandInstructions in Code;
    cbn [groupSteps groupWidth highTier subtract18 disp32 List.app Nat.add] in Code, Next |- *.
  all: advance Code; cbn [readOp]; rewrite writeReg64; cbn [All].
  all: advance Code; cbn [readOp]; rewrite writeReg64; cbn [All].
  1,2: advance Code; cbn [readOp]; rewrite writeReg64; cbn [All].
  1,2: advance Code; rewrite readReg64; cbn [readOp All]; intro af; rewrite writeReg64; cbn [All].
  1,2: advance Code; cbn [readOp readRM]; apply readMem_wp; exists (U w);
    split; [rewrite scaled_tier by reflexivity; exact Read|rewrite W_U, writeReg64; cbn [All]].
  3,4: unfold groupRead in Read; cbn [disp32 highTier] in Read; rewrite Z.add_0_r in Read.
  3: advance Code; cbn [readOp readRM]; apply readMem_wp; exists (U w);
    split; [exact Read|rewrite W_U, writeReg64; cbn [All]].
  1,3: advance Code; cbn [readOp]; rewrite readReg64, writeReg64; cbn [All].
  1-3: advance Code; rewrite readReg64; cbn [readOp]; rewrite readReg64; cbn [All].
  4: advance Code; rewrite readReg64; cbn [readOp readRM]; apply readMem_wp;
    exists (U w); split; [exact Read|rewrite W_U; cbn [All]].
  all: eapply finish_group with (origin:=d); [exact Code| |exact Pass|preserve_registers|].
  all: try reflexivity.
  all: intros e Frame; rewrite !offset_add; exact (Next e Frame).
Qed.
End X64CapGroupRun.
Print Assumptions X64CapGroupRun.group_success.
