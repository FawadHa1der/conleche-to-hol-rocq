(** checker.s lines 181077–181106. The tag-one arm advances past the
    length word, checks the resulting byte interval, then enters the
    character scan. Both skipped JMPs are decoded as well. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckAPinBytes
  X64RomNameBytes X64RomBlock X64RomBlockOps AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64CheckAPinBytes
  X64RomNameBytes X64RomBlock X64RomBlockOps AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomSpanBytes.

Definition spanBytes : list Z := [
  72;139;68;36;24; 72;131;192;8; 72;137;68;36;48; 72;139;68;36;32;
  72;137;68;36;56; 72;139;68;36;48; 72;3;68;36;56; 73;59;135;208;5;0;0;
  119;17; 72;139;68;36;48; 72;3;68;36;56; 72;59;68;36;48; 115;10;
  233;8;186;245;255; 233;171;1;0;0;
  72;139;68;36;48; 72;3;68;36;56; 72;137;68;36;96; 73;139;151;208;5;0;0;
  72;139;68;36;96; 72;57;208; 15;135;223;185;245;255; 72;139;68;36;48;
  72;59;68;36;96; 15;135;207;185;245;255; 73;139;79;24; 72;59;68;36;96; 115;31].
Definition span := MkBlock 279 spanBytes.
Lemma span_length : List.length spanBytes = 133%nat.
Proof. reflexivity. Qed.

Lemma op_279 b : BlockRow span b 279 5 (W 0) (getLocal RAX 3).
Proof. row_literal. Qed.
Lemma op_284 b : BlockRow span b 284 4 (W 0) (Bin Add (Reg RAX) (Imm 8)).
Proof. row_literal. Qed.
Lemma op_288 b : BlockRow span b 288 5 (W 0) (putLocal 6 RAX).
Proof. row_literal. Qed.
Lemma op_293 b : BlockRow span b 293 5 (W 0) (getLocal RAX 4).
Proof. row_literal. Qed.
Lemma op_298 b : BlockRow span b 298 5 (W 0) (putLocal 7 RAX).
Proof. row_literal. Qed.
Lemma op_303 b : BlockRow span b 303 5 (W 0) (getLocal RAX 6).
Proof. row_literal. Qed.
Lemma op_308 b : BlockRow span b 308 5 (W 0) (addLocal 7).
Proof. row_literal. Qed.
Lemma op_313 b : BlockRow span b 313 7 (W 0) (Cmp (Reg RAX) (RM (Mem (slot R15 1488)))).
Proof. row_literal. Qed.
Lemma op_320 b : BlockRow span b 320 2 (romNameOffset b 339) (JumpIf CA EmptyString).
Proof. row_relative constr:(17%Z). Qed.
Lemma op_322 b : BlockRow span b 322 5 (W 0) (getLocal RAX 6).
Proof. row_literal. Qed.
Lemma op_327 b : BlockRow span b 327 5 (W 0) (addLocal 7).
Proof. row_literal. Qed.
Lemma op_332 b : BlockRow span b 332 5 (W 0) (cmpLocal 6).
Proof. row_literal. Qed.
Lemma op_337 b : BlockRow span b 337 2 (romNameOffset b 349) (JumpIf CAE EmptyString).
Proof. row_relative constr:(10%Z). Qed.
Lemma op_339 b : BlockRow span b 339 5 (pinErrorPC b) (Jump EmptyString).
Proof. row_relative constr:((-673272)%Z). Qed.
Lemma op_344 b : BlockRow span b 344 5 (romNameOffset b 776) (Jump EmptyString).
Proof. row_relative constr:(427%Z). Qed.
Lemma op_349 b : BlockRow span b 349 5 (W 0) (getLocal RAX 6).
Proof. row_literal. Qed.
Lemma op_354 b : BlockRow span b 354 5 (W 0) (addLocal 7).
Proof. row_literal. Qed.
Lemma op_359 b : BlockRow span b 359 5 (W 0) (putLocal 12 RAX).
Proof. row_literal. Qed.
Lemma op_364 b : BlockRow span b 364 7 (W 0) (Mov64 (Reg RDX) (RM (Mem (slot R15 1488)))).
Proof. row_literal. Qed.
Lemma op_371 b : BlockRow span b 371 5 (W 0) (getLocal RAX 12).
Proof. row_literal. Qed.
Lemma op_376 b : BlockRow span b 376 3 (W 0) (Cmp (Reg RAX) (RM (Reg RDX))).
Proof. row_literal. Qed.
Lemma op_379 b : BlockRow span b 379 6 (pinErrorPC b) (JumpIf CA EmptyString).
Proof. row_relative constr:((-673313)%Z). Qed.
Lemma op_385 b : BlockRow span b 385 5 (W 0) (getLocal RAX 6).
Proof. row_literal. Qed.
Lemma op_390 b : BlockRow span b 390 5 (W 0) (cmpLocal 12).
Proof. row_literal. Qed.
Lemma op_395 b : BlockRow span b 395 6 (pinErrorPC b) (JumpIf CA EmptyString).
Proof. row_relative constr:((-673329)%Z). Qed.
Lemma op_401 b : BlockRow span b 401 4 (W 0) (Mov64 (Reg RCX) (RM (Mem (slot R15 24)))).
Proof. row_literal. Qed.
Lemma op_405 b : BlockRow span b 405 5 (W 0) (cmpLocal 12).
Proof. row_literal. Qed.
Lemma op_410 b : BlockRow span b 410 2 (romNameOffset b 443) (JumpIf CAE EmptyString).
Proof. row_relative constr:(31%Z). Qed.

End X64RomSpanBytes.
