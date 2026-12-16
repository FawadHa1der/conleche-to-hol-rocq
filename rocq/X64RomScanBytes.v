(** Character scan and dispatch in checker.s lines 181108–181121.
    The JB goes backwards by 31 bytes. The two JMPs after the JE
    belong to the image but are skipped for the first reader. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckAPinBytes
  X64RomNameBytes X64RomBlock X64RomBlockOps.
Import ListNotations X64Words X64 X64Memory X64CheckAPinBytes
  X64RomNameBytes X64RomBlock X64RomBlockOps.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomScanBytes.

Definition scanBytes : list Z := [
  72;15;182;20;1; 73;15;182;148;23;175;19;0;0; 72;131;250;0; 117;11;
  72;131;192;1; 72;59;68;36;96; 114;225;
  72;137;68;36;72; 72;139;68;36;72; 72;59;68;36;96; 116;10;
  233;143;185;245;255; 233;50;1;0;0].
Definition scanBlock := MkBlock 412 scanBytes.
Lemma scan_length : List.length scanBytes = 58%nat.
Proof. reflexivity. Qed.

Lemma op_412 b : BlockRow scanBlock b 412 5 (W 0) (MovZX8 RDX (Addr RCX (Some (RAX,Sc1)) 0)).
Proof. row_literal. Qed.
Lemma op_417 b : BlockRow scanBlock b 417 9 (W 0) (MovZX8 RDX (Addr R15 (Some (RDX,Sc1)) 5039)).
Proof. row_literal. Qed.
Lemma op_426 b : BlockRow scanBlock b 426 4 (W 0) (Cmp (Reg RDX) (Imm 0)).
Proof. row_literal. Qed.
Lemma op_430 b : BlockRow scanBlock b 430 2 (romNameOffset b 443) (JumpIf CNE EmptyString).
Proof. row_relative constr:(11%Z). Qed.
Lemma op_432 b : BlockRow scanBlock b 432 4 (W 0) (Bin Add (Reg RAX) (Imm 1)).
Proof. row_literal. Qed.
Lemma op_436 b : BlockRow scanBlock b 436 5 (W 0) (cmpLocal 12).
Proof. row_literal. Qed.
Lemma op_441 b : BlockRow scanBlock b 441 2 (romNameOffset b 412) (JumpIf CB EmptyString).
Proof. row_relative constr:((-31)%Z). Qed.
Lemma op_443 b : BlockRow scanBlock b 443 5 (W 0) (putLocal 9 RAX).
Proof. row_literal. Qed.
Lemma op_448 b : BlockRow scanBlock b 448 5 (W 0) (getLocal RAX 9).
Proof. row_literal. Qed.
Lemma op_453 b : BlockRow scanBlock b 453 5 (W 0) (cmpLocal 12).
Proof. row_literal. Qed.
Lemma op_458 b : BlockRow scanBlock b 458 2 (romNameOffset b 470) (JumpIf CE EmptyString).
Proof. row_relative constr:(10%Z). Qed.
Lemma op_460 b : BlockRow scanBlock b 460 5 (pinErrorPC b) (Jump EmptyString).
Proof. row_relative constr:((-673393)%Z). Qed.
Lemma op_465 b : BlockRow scanBlock b 465 5 (romNameOffset b 776) (Jump EmptyString).
Proof. row_relative constr:(306%Z). Qed.

End X64RomScanBytes.
