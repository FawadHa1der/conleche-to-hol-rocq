(** ROM allocation cursor and capacity checks in checker.s 181123–181147.
    Both JAE branches skip two unconditional direct jumps. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckAPinBytes
  X64RomNameBytes X64RomBlock X64RomBlockOps AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64CheckAPinBytes
  X64RomNameBytes X64RomBlock X64RomBlockOps AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomArenaBytes.

Definition arenaBytes : list Z := [
  73;139;135;64;168;0;0;
  72;137;68;36;64;
  72;139;68;36;64;
  72;193;232;40;
  72;137;68;36;80;
  72;184;255;255;255;255;255;0;0;0;
  72;35;68;36;64;
  72;137;68;36;88;
  72;139;68;36;80;
  72;131;224;1;
  73;139;132;199;216;5;0;0;
  72;59;68;36;88;
  115;10;
  233;63;185;245;255;
  233;226;0;0;0;
  72;139;68;36;80;
  72;131;224;1;
  73;139;132;199;216;5;0;0;
  72;43;68;36;88;
  72;59;68;36;56;
  115;10;
  233;24;185;245;255;
  233;187;0;0;0].
Definition arenaBlock := MkBlock 470 arenaBytes.
Lemma arena_length : List.length arenaBytes = 119%nat.
Proof. reflexivity. Qed.

Lemma op_470 b : BlockRow arenaBlock b 470 7 (W 0) (Mov64 (Reg RAX) (RM (Mem (slot R15 43072)))).
Proof. row_literal. Qed.
Lemma op_477 b : BlockRow arenaBlock b 477 5 (W 0) (putLocal 8 RAX).
Proof. row_literal. Qed.
Lemma op_482 b : BlockRow arenaBlock b 482 5 (W 0) (getLocal RAX 8).
Proof. row_literal. Qed.
Lemma op_487 b : BlockRow arenaBlock b 487 4 (W 0) (Shift Shr (Reg RAX) (CImm 40)).
Proof. row_literal. Qed.
Lemma op_491 b : BlockRow arenaBlock b 491 5 (W 0) (putLocal 10 RAX).
Proof. row_literal. Qed.
Lemma op_496 b : BlockRow arenaBlock b 496 10 (W 0) (Mov64 (Reg RAX) (Imm 1099511627775)).
Proof. row_literal. Qed.
Lemma op_506 b : BlockRow arenaBlock b 506 5 (W 0) (Bin And (Reg RAX) (RM (Mem (localAddr 8)))).
Proof. row_literal. Qed.
Lemma op_511 b : BlockRow arenaBlock b 511 5 (W 0) (putLocal 11 RAX).
Proof. row_literal. Qed.
Lemma op_516 b : BlockRow arenaBlock b 516 5 (W 0) (getLocal RAX 10).
Proof. row_literal. Qed.
Lemma op_521 b : BlockRow arenaBlock b 521 4 (W 0) (Bin And (Reg RAX) (Imm 1)).
Proof. row_literal. Qed.
Lemma op_525 b : BlockRow arenaBlock b 525 8 (W 0) (Mov64 (Reg RAX) (RM (Mem (Addr R15 (Some (RAX,Sc8)) 1496)))).
Proof. row_literal. Qed.
Lemma op_533 b : BlockRow arenaBlock b 533 5 (W 0) (cmpLocal 11).
Proof. row_literal. Qed.
Lemma op_538 b : BlockRow arenaBlock b 538 2 (romNameOffset b 550) (JumpIf CAE EmptyString).
Proof. row_relative constr:(10%Z). Qed.
Lemma op_540 b : BlockRow arenaBlock b 540 5 (pinErrorPC b) (Jump EmptyString).
Proof. row_relative constr:((-673473)%Z). Qed.
Lemma op_545 b : BlockRow arenaBlock b 545 5 (romNameOffset b 776) (Jump EmptyString).
Proof. row_relative constr:(226%Z). Qed.
Lemma op_550 b : BlockRow arenaBlock b 550 5 (W 0) (getLocal RAX 10).
Proof. row_literal. Qed.
Lemma op_555 b : BlockRow arenaBlock b 555 4 (W 0) (Bin And (Reg RAX) (Imm 1)).
Proof. row_literal. Qed.
Lemma op_559 b : BlockRow arenaBlock b 559 8 (W 0) (Mov64 (Reg RAX) (RM (Mem (Addr R15 (Some (RAX,Sc8)) 1496)))).
Proof. row_literal. Qed.
Lemma op_567 b : BlockRow arenaBlock b 567 5 (W 0) (Bin Sub (Reg RAX) (RM (Mem (localAddr 11)))).
Proof. row_literal. Qed.
Lemma op_572 b : BlockRow arenaBlock b 572 5 (W 0) (cmpLocal 7).
Proof. row_literal. Qed.
Lemma op_577 b : BlockRow arenaBlock b 577 2 (romNameOffset b 589) (JumpIf CAE EmptyString).
Proof. row_relative constr:(10%Z). Qed.
Lemma op_579 b : BlockRow arenaBlock b 579 5 (pinErrorPC b) (Jump EmptyString).
Proof. row_relative constr:((-673512)%Z). Qed.
Lemma op_584 b : BlockRow arenaBlock b 584 5 (romNameOffset b 776) (Jump EmptyString).
Proof. row_relative constr:(187%Z). Qed.

End X64RomArenaBytes.
