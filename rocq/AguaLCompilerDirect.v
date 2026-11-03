(** Exact aluDirect/binDirect lowering for simple source operands, including
    arbitrary byte-memory operands and all undefined flag outcomes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare
  X64Frames X64CompilerBin AguaLOperands AguaLCompilerCompose.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames
  X64CompilerBin AguaLOperands AguaLCompilerCompose.
Set Implicit Arguments.
Module AguaLCompilerDirect.
Definition aluDirect op dst o := match op with
  | BAdd=>Some (Bin Add dst o) | BSub=>Some (Bin Sub dst o)
  | BAnd=>Some (Bin And dst o) | BOr=>Some (Bin Or dst o) | BXor=>Some (Bin Xor dst o)
  | _=>None end.
Definition binDirect op o := match op,o with
  | BMul,RM m=>Some (IMul RAX (RM m)) | _,_=>aluDirect op (Reg RAX) o end.
Theorem binDirect_interp A op o i d v labels pc (next : data -> effect A) jump Q :
  binDirect op o=Some i -> operandValue d o=Some v ->
  (forall t, Result d t RAX (evalBin op (regs d RAX) v) -> All Q (next t)) ->
  All Q (interp labels pc i d next jump).
Proof.
  intros C O K. destruct op; cbn [binDirect aluDirect] in C; try discriminate.
  - inversion C; subst i; cbn [interp]. eapply readOp_value; [exact O|].
    rewrite readReg64,writeReg64. apply K. cbn [evalBin]. rewrite add_comm. apply result_one.
  - inversion C; subst i; cbn [interp]. eapply readOp_value; [exact O|].
    rewrite readReg64,writeReg64. apply K; apply result_one.
  - destruct o; [|discriminate]. inversion C; subst i; cbn [interp]. rewrite readReg64.
    eapply readOp_value; [exact O|]. cbn [undefinedProduct All].
    intros sf zf af pf; apply K; apply result_one_flags_after.
  - inversion C; subst i; cbn [interp]. rewrite readReg64.
    eapply readOp_value; [exact O|]. cbn [All]; intro af; rewrite writeReg64.
    apply K; apply result_one.
  - inversion C; subst i; cbn [interp]. rewrite readReg64.
    eapply readOp_value; [exact O|]. cbn [All]; intro af; rewrite writeReg64.
    apply K; apply result_one.
  - inversion C; subst i; cbn [interp]. rewrite readReg64.
    eapply readOp_value; [exact O|]. cbn [All]; intro af; rewrite writeReg64.
    apply K; apply result_one.
Qed.
Theorem binDirect_correct op o i d v :
  binDirect op o=Some i -> operandValue d o=Some v ->
  Triple [Instruction i] (fun t=>t=d)
    (fun t=>ValueFrame emptyRegion d t (evalBin op (regs d RAX) v)).
Proof.
  intros C O p h k s K H E N; subst s.
  eapply ev_instruction; [eapply segment_instruction; exact H|].
  eapply binDirect_interp; [exact C|exact O|]. intros t R.
  cbn [All]. replace (Datatypes.S k) with (k+1)%nat by apply Nat.add_1_r.
  apply N; apply frame_binResult; exact R.
Qed.
Print Assumptions binDirect_correct.
End AguaLCompilerDirect.
