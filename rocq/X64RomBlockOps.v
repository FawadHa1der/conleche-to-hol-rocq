(** Reusable scalar rules with a decoded row and a live block image.
    Targets and instruction widths come from the decoding proof.
    A local slot is an eight-byte word indexed from RSP. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory
  X64CheckAPinStart X64RomNamesHead X64RomNameBytes X64RomBlock X64NanonResumeNumeric
  AguaLCompilerLeaf.
Import X64Words X64 X64Proofs X64Memory
  X64CheckAPinStart X64RomNamesHead X64RomNameBytes X64RomBlock X64NanonResumeNumeric
  AguaLCompilerLeaf.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomBlockOps.
Local Opaque load.

Definition localAddr j := slot RSP (Z.of_nat (8*j)).
Definition getLocal r j := Mov64 (Reg r) (RM (Mem (localAddr j))).
Definition putLocal j r := Mov64 (Mem (localAddr j)) (RM (Reg r)).
Definition addLocal j := Bin Add (Reg RAX) (RM (Mem (localAddr j))).
Definition cmpLocal j := Cmp (Reg RAX) (RM (Mem (localAddr j))).
Definition addAcc d v :=
  let acc := regs d RAX in let sum := add v acc in
  setReg (setFlags d (addFlags v acc sum)) RAX sum.
Definition cmpAcc d v :=
  let acc := regs d RAX in setFlags d (subFlags acc v (sub acc v)).

Lemma local_address d j : addr d (localAddr j) = offset (regs d RSP) (8*j).
Proof. exact (pin_sp_address d (8*j)). Qed.
Lemma slot_value {d j v} : NameSlot d j v ->
  load 8 (dmem d) (addr d (localAddr j)) = Some (U v).
Proof. rewrite local_address. exact (fun H => H). Qed.

Lemma memory_operand {A} d a (k : word -> data -> effect A) :
  readOp d (RM (Mem a)) k = readMem 8 d (addr d a) k.
Proof. reflexivity. Qed.

Section Steps.
Context {c : Block} {b : Z} {i width n : nat} {Q : state -> Prop}.
Variable d : data.

Lemma get_slot {r j} v :
  BlockRow c b i width (W 0) (getLocal r j) -> BlockImage c b (dmem d) ->
  NameSlot d j v ->
  resume n Q (State (setReg d r v) (romNameOffset b (i+width))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Row Image Slot Next. eapply (block_step d Row Image).
  cbn [getLocal interp readOp readRM]. apply readMem_wp. exists (U v).
  split; [exact (slot_value Slot)|]. rewrite W_U, writeReg64. exact Next.
Qed.

Lemma set_slot {r j} v :
  BlockRow c b i width (W 0) (putLocal j r) -> BlockImage c b (dmem d) ->
  regs d r = v ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) (8*j)) = Some old) ->
  resume n Q (State (pinWrite d (8*j) v) (romNameOffset b (i+width))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Row Image Value Own Next. eapply (block_step d Row Image).
  cbn [putLocal interp readOp]. rewrite readReg64, Value. cbn [writeRM].
  rewrite local_address. apply writeMem_wp. exact (conj Own Next).
Qed.

Lemma get_mem {r a} v :
  BlockRow c b i width (W 0) (Mov64 (Reg r) (RM (Mem a))) -> BlockImage c b (dmem d) ->
  load 8 (dmem d) (addr d a) = Some (U v) ->
  resume n Q (State (setReg d r v) (romNameOffset b (i+width))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Row Image Read Next. eapply (block_step d Row Image).
  cbn [interp readOp readRM]. apply readMem_wp. exists (U v).
  split; [exact Read|]. rewrite W_U, writeReg64. exact Next.
Qed.

Lemma sum_slot {j} v :
  BlockRow c b i width (W 0) (addLocal j) -> BlockImage c b (dmem d) ->
  NameSlot d j v ->
  resume n Q (State (addAcc d v) (romNameOffset b (i+width))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Row Image Slot Next. eapply (block_step d Row Image).
  cbn [addLocal interp]. rewrite memory_operand. apply readMem_wp. exists (U v).
  split; [exact (slot_value Slot)|]. rewrite W_U, readReg64, writeReg64. exact Next.
Qed.

Lemma sum_imm {k} :
  BlockRow c b i width (W 0) (Bin Add (Reg RAX) (Imm k)) -> BlockImage c b (dmem d) ->
  resume n Q (State (addAcc d (W k)) (romNameOffset b (i+width))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Row Image Next. eapply (block_step d Row Image).
  cbn [interp readOp]. rewrite readReg64, writeReg64. exact Next.
Qed.

Lemma cmp_mem {a} v :
  BlockRow c b i width (W 0) (Cmp (Reg RAX) (RM (Mem a))) -> BlockImage c b (dmem d) ->
  load 8 (dmem d) (addr d a) = Some (U v) ->
  resume n Q (State (cmpAcc d v) (romNameOffset b (i+width))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Row Image Read Next. eapply (block_step d Row Image).
  cbn [interp]. rewrite readReg64. cbn [readOp readRM].
  apply readMem_wp. exists (U v). split; [exact Read|]. rewrite W_U. exact Next.
Qed.

Lemma cmp_slot {j} v :
  BlockRow c b i width (W 0) (cmpLocal j) -> BlockImage c b (dmem d) ->
  NameSlot d j v ->
  resume n Q (State (cmpAcc d v) (romNameOffset b (i+width))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Row Image Slot Next. unfold cmpLocal in Row.
  exact (cmp_mem v Row Image (slot_value Slot) Next).
Qed.

Lemma cmp_reg {r} :
  BlockRow c b i width (W 0) (Cmp (Reg RAX) (RM (Reg r))) -> BlockImage c b (dmem d) ->
  resume n Q (State (cmpAcc d (regs d r)) (romNameOffset b (i+width))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Row Image Next. eapply (block_step d Row Image).
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64. exact Next.
Qed.

Lemma fall {target cc} :
  BlockRow c b i width target (JumpIf cc EmptyString) -> BlockImage c b (dmem d) ->
  test cc (status d) = false ->
  resume n Q (State d (romNameOffset b (i+width))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Row Image Test Next. eapply (block_step d Row Image).
  cbn [interp]. rewrite Test. exact Next.
Qed.

Lemma take {target cc} :
  BlockRow c b i width target (JumpIf cc EmptyString) -> BlockImage c b (dmem d) ->
  test cc (status d) = true ->
  resume n Q (State d target) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Row Image Test Next. eapply (block_step d Row Image).
  cbn [interp]. rewrite Test. exact Next.
Qed.
End Steps.

Lemma not_above x y :
  U x <= U y -> test CA (subFlags x y (sub x y)) = false.
Proof.
  intro Bound. cbn [test]. rewrite sub_carry_unsigned, sub_zero_equal.
  destruct (U x <? U y) eqn:Cmp; [reflexivity|].
  apply Z.ltb_ge in Cmp. rewrite (proj2 (Z.eqb_eq (U x) (U y)) ltac:(lia)). reflexivity.
Qed.

End X64RomBlockOps.
