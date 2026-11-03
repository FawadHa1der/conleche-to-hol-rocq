(** Actual shift-by-three and register-add pointer arithmetic used by bulk
    word pointers and tiered descriptor pointers. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64RegFrame X64CompilerBin
  AguaLCompilerShift AguaLGenContract AguaLGenPrimitive.
Import ListNotations X64Words X64 X64Parse X64Hoare X64RegFrame X64CompilerBin AguaLCompilerShift AguaLGenContract AguaLGenPrimitive.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLScaledPointer.
Definition scaled8 v := W (8*U v).
Lemma shifted_three v : shifted true v 3=scaled8 v.
Proof.
  unfold shifted,scaled8; change (W (Z.shiftl (U v) 3)=W (8*U v)).
  rewrite Z.shiftl_mul_pow2 by lia; f_equal; ring.
Qed.
Definition scaleAdd target base := [Instruction (Shift Shl (Reg target) (CImm 3));Instruction (Bin Add (Reg target) (RM (Reg base)))].
Theorem scaleAdd_correct target base d : target<>base ->
  Triple (scaleAdd target base) (fun t=>t=d)
    (fun t=>RegValue (oneReg target) d t target (add (scaled8 (regs d target)) (regs d base))).
Proof.
  intro Different; change (Triple ([Instruction (shiftTo true target 3)]++[Instruction (Bin Add (Reg target) (RM (Reg base)))])
    (fun t=>t=d) (fun t=>RegValue (oneReg target) d t target (add (scaled8 (regs d target)) (regs d base)))).
  eapply triple_bind; [apply shiftTo_correct|]. intros mid Shifted.
  eapply triple_weaken; [intros t E; exact E| |apply (@aluOp_correct BAdd target (RM (Reg base)) _ mid (regs d base)); [reflexivity|]].
  - intros t Added; constructor.
    + eapply frame_continue; [exact (rv_frame Shifted)|exact (rv_frame Added)|auto].
    + rewrite (rv_value Added),(rv_value Shifted),shifted_three; reflexivity.
  - change (Some (regs mid base)=Some (regs d base)); rewrite (rf_regs (rv_frame Shifted) base); [reflexivity|unfold oneReg; congruence].
Qed.
Lemma scaled_pointer_value base index : add (scaled8 index) base=W (U base+8*U index).
Proof.
  unfold add,scaled8; rewrite U_W,W_add_mod; f_equal; ring.
Qed.
Print Assumptions scaleAdd_correct.
End AguaLScaledPointer.
