(** Bounds failures reach ca_error with a proved scratch/memory frame. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64ExitHoare X64Frames X64FrameExit
  AguaL AguaLCompileExpr AguaLCompilerLoad AguaLCompilerRead AguaLHeapView AguaLRomRead AguaLErrorFacts.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64ExitHoare X64Frames X64FrameExit
  AguaLCompileExpr AguaLCompilerLoad AguaLCompilerRead AguaLHeapView AguaLRomRead AguaLErrorFacts.
Open Scope string_scope.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLReadFramedErrors.
Theorem checked_read_exits_framed A kind ln bs d n :
  load 8 (dmem d) (addr d ln)=Some n -> 0<=n<wordModulus -> n<=U (regs d RAX) ->
  FrameExits (checkedReadCode kind ln bs) "ca_error" A d.
Proof.
  intros L Bound Index p h k t K C Same N; subst t; unfold checkedReadCode in C.
  eapply ev_cmpRM; [eapply segment_instruction; exact C|exact L|].
  change (Eventually (hostExecutable h) K (State (lengthCompared d n) (addrOf h (Datatypes.S k)))).
  eapply ev_branch; [eapply segment_instruction; exact (segment_tail C)|].
  cbn [machine]; rewrite length_check_oob by assumption; apply N; apply frame_setFlags.
Qed.
Theorem byte_read_exits_framed A ctx w l d a ln bs err : ByteFacts ctx w l d a ->
  addr d ln=descriptor d (bytesLength ctx a) -> AguaL.ld8 (AguaL.heap l) a (regs d RAX)=AguaL.Error err ->
  FrameExits (checkedReadCode Read8 ln bs) "ca_error" A d.
Proof.
  intros F L E; eapply checked_read_exits_framed; [rewrite L; exact (byteLengthReads F)|
    pose proof (byteLengthFits F); lia|eapply byte_error; exact E].
Qed.
Theorem word_read_exits_framed A ctx w l d a ln bs err : WordFacts ctx w l d a ->
  addr d ln=descriptor d (wordsLength ctx a) -> AguaL.ld64 (AguaL.heap l) a (regs d RAX)=AguaL.Error err ->
  FrameExits (checkedReadCode Read64 ln bs) "ca_error" A d.
Proof.
  intros F L E; eapply checked_read_exits_framed; [rewrite L; exact (wordLengthReads F)|
    pose proof (wordLengthFits F); unfold wordModulus in *; lia|eapply word_error; exact E].
Qed.
Theorem packed_read_exits_framed A ctx w l d a ln bs err : WordFacts ctx w l d a ->
  addr d ln=descriptor d (halvesLength ctx a) -> AguaL.ld32 (AguaL.heap l) a (regs d RAX)=AguaL.Error err ->
  FrameExits (checkedReadCode Read32 ln bs) "ca_error" A d.
Proof.
  intros F L E; eapply checked_read_exits_framed; [rewrite L; exact (halfLengthReads F)|
    pose proof (wordLengthFits F); unfold wordModulus in *; lia|eapply packed_error; exact E].
Qed.
Theorem half_read_exits_framed A ctx w l d a ln bs high err : WordFacts ctx w l d a ->
  addr d ln=descriptor d (wordsLength ctx a) ->
  AguaL.mapResult (AguaL.half32b high) (AguaL.ld64 (AguaL.heap l) a (regs d RAX))=AguaL.Error err ->
  FrameExits (checkedReadCode (ReadHalf high) ln bs) "ca_error" A d.
Proof.
  intros F L E; eapply checked_read_exits_framed; [rewrite L; exact (wordLengthReads F)|
    pose proof (wordLengthFits F); unfold wordModulus in *; lia|eapply half_error; exact E].
Qed.
Theorem rom_read_exits_framed A ctx xs d err : RomFacts ctx d xs -> AguaL.ldc xs (regs d RAX)=AguaL.Error err ->
  FrameExits (romReadCode ctx xs) "ca_error" A d.
Proof.
  intros [Fit Data] Eval p h k t K C Same N; subst t.
  pose proof (rom_error xs (regs d RAX) Eval) as Bound; unfold romReadCode in C.
  eapply ev_cmpRI; [eapply segment_instruction; exact C|].
  change (Eventually (hostExecutable h) K (State (lengthCompared d (Z.of_nat (List.length xs))) (addrOf h (Datatypes.S k)))).
  eapply ev_branch; [eapply segment_instruction; exact (segment_tail C)|].
  cbn [machine]; rewrite length_check_oob by lia; apply N; apply frame_setFlags.
Qed.
Print Assumptions packed_read_exits_framed.
End AguaLReadFramedErrors.
