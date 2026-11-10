(** Efficient binary computation of the exact setup-stub instructions. It
    is proved equal to the natural-coordinate ABI emitter, not assumed. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse AguaLCompilerLeaf AguaLCompileExpr
  AguaLAbiLayout AguaLAbiStores AguaLAbiStub AguaLAbiBinaryValues.
Import ListNotations X64Words X64 X64Parse AguaLCompilerLeaf AguaLCompileExpr
  AguaLAbiLayout AguaLAbiStores AguaLAbiStub AguaLAbiBinaryValues.
Open Scope Z_scope.
Open Scope string_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLAbiBinaryCode.
Local Opaque Nat.pow abiSlot abiStack abiWords.
Definition setupCodeZ off v := match v with
| BinaryReg r=>[movMR (slot R8 off) r]
| BinaryImm w=>[movRI RAX w;movMR (slot R8 off) RAX]
| BinaryAddr a=>[movRI RAX (W a);Instruction (Bin Add (Reg RAX) (RM (Reg R8)));movMR (slot R8 off) RAX] end.
Fixpoint storesCodeZ off values := match values with []=>[]|v::vs=>setupCodeZ off v++storesCodeZ (off+8) vs end.
Definition abiHeadZ t := [Label abiSetupLabel;
  movRI RAX (W ((2^35)*Z.of_nat (nslot t)));Instruction (Cmp (Reg R9) (RM (Reg RAX)));Instruction (JumpIf CB abiDeclineLabel);
  Instruction (Cmp (Reg RSI) (Imm 0));Instruction (JumpIf CL abiDeclineLabel);
  Instruction (Cmp (Reg RCX) (Imm 0));Instruction (JumpIf CL abiDeclineLabel)].
Definition abiTailZ := [movRR RDI R8;movRI RSI (W (2^62-2));Instruction (Jump "ca_enter");
  Label abiDeclineLabel;movRI RAX (W 0);movRI RDX (W 1);Instruction Ret].
Definition abiStubZ t := abiHeadZ t++storesCodeZ 0 (abiValuesZ t)++abiTailZ.
Lemma setup_code_binary off v : setupCodeZ (Z.of_nat off) (liftSetup v)=setupCode off v.
Proof. destruct v; reflexivity. Qed.
Lemma stores_code_binary off vs : storesCodeZ (Z.of_nat off) (map liftSetup vs)=storesCode off vs.
Proof.
  revert off; induction vs as [|v vs IH]; intro off; [reflexivity|].
  cbn [map storesCodeZ storesCode]; rewrite setup_code_binary.
  replace (Z.of_nat off+8) with (Z.of_nat (off+8)) by (rewrite Nat2Z.inj_add; reflexivity); rewrite IH; reflexivity.
Qed.
Lemma abi_fuel_binary : Z.of_nat abiFuelM=2^62-2.
Proof.
  assert (Bound:(2<=2^62)%nat) by (change (2^1<=2^62)%nat; apply Nat.pow_le_mono_r; lia).
  unfold abiFuelM,abiFuel,abiInl; rewrite !Nat2Z.inj_sub by lia; rewrite Nat2Z.inj_pow; reflexivity.
Qed.
Lemma abi_head_binary t : abiHeadZ t=abiHead t.
Proof. unfold abiHeadZ,abiHead,abiNeed; rewrite Nat2Z.inj_mul,abi_slot_value; reflexivity. Qed.
Lemma abi_tail_binary : abiTailZ=abiTail.
Proof. unfold abiTailZ,abiTail; rewrite abi_fuel_binary; reflexivity. Qed.
Theorem abi_stub_binary t : abiStubZ t=abiStub t.
Proof. unfold abiStubZ,abiStub; rewrite abi_head_binary,abi_values_binary,abi_tail_binary; rewrite (stores_code_binary 0); reflexivity. Qed.
Print Assumptions abi_stub_binary.
End AguaLAbiBinaryCode.
