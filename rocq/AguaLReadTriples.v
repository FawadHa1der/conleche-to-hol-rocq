(** Abstract frame postconditions for verified concrete read blocks. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64Frames
  AguaL AguaLCompileExpr AguaLCompilerRead AguaLCompilerCompose AguaLReadRefinement AguaLHeapView AguaLRomRead AguaLBlockRead.
Import X64Words X64 X64Parse X64Layout X64Hoare X64Frames
  AguaLCompilerRead AguaLCompilerCompose AguaLReadRefinement AguaLHeapView AguaLRomRead AguaLBlockRead.
Set Implicit Arguments.
Module AguaLReadTriples.
Theorem byte_read_triple ctx w l d a ln bs value :
  ByteFacts ctx w l d a ->
  addr d ln=descriptor d (AguaLCompileExpr.bytesLength ctx a) ->
  addr d bs=descriptor d (AguaLCompileExpr.bytesBase ctx a) ->
  AguaL.ld8 (AguaL.heap l) a (regs d RAX)=AguaL.Ok value ->
  Triple (checkedReadCode Read8 ln bs) (fun t=>t=d)
    (fun t=>ValueFrame emptyRegion d t value).
Proof.
  intros F L B E p h k t K C Same N; subst t.
  eapply read_byte_refines; [exact F|exact L|exact B|exact E|exact C|].
  replace (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S k)))) with (k+4)%nat by lia.
  apply N,checkedRead_frame.
Qed.
Theorem word_read_triple ctx w l d a ln bs value :
  WordFacts ctx w l d a ->
  addr d ln=descriptor d (AguaLCompileExpr.wordsLength ctx a) ->
  addr d bs=descriptor d (AguaLCompileExpr.wordsBase ctx a) ->
  AguaL.ld64 (AguaL.heap l) a (regs d RAX)=AguaL.Ok value ->
  Triple (checkedReadCode Read64 ln bs) (fun t=>t=d)
    (fun t=>ValueFrame emptyRegion d t value).
Proof.
  intros F L B E p h k t K C Same N; subst t.
  eapply read_word_refines; [exact F|exact L|exact B|exact E|exact C|].
  replace (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S k)))) with (k+4)%nat by lia.
  apply N,checkedRead_frame.
Qed.
Theorem packed_read_triple ctx w l d a ln bs value :
  WordFacts ctx w l d a ->
  addr d ln=descriptor d (AguaLCompileExpr.halvesLength ctx a) ->
  addr d bs=descriptor d (AguaLCompileExpr.wordsBase ctx a) ->
  AguaL.ld32 (AguaL.heap l) a (regs d RAX)=AguaL.Ok value ->
  Triple (checkedReadCode Read32 ln bs) (fun t=>t=d)
    (fun t=>ValueFrame emptyRegion d t value).
Proof.
  intros F L B E p h k t K C Same N; subst t.
  eapply read_packed_refines; [exact F|exact L|exact B|exact E|exact C|].
  replace (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S k)))) with (k+4)%nat by lia.
  apply N,checkedRead_frame.
Qed.
Theorem half_read_triple ctx w l d a ln bs high value :
  WordFacts ctx w l d a ->
  addr d ln=descriptor d (AguaLCompileExpr.wordsLength ctx a) ->
  addr d bs=descriptor d (AguaLCompileExpr.wordsBase ctx a) ->
  AguaL.mapResult (AguaL.half32b high) (AguaL.ld64 (AguaL.heap l) a (regs d RAX))=AguaL.Ok value ->
  Triple (checkedReadCode (ReadHalf high) ln bs) (fun t=>t=d)
    (fun t=>ValueFrame emptyRegion d t value).
Proof.
  intros F L B E p h k t K C Same N; subst t.
  eapply read_half_refines; [exact F|exact L|exact B|exact E|exact C|].
  replace (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S k)))) with (k+4)%nat by lia.
  apply N,checkedRead_frame.
Qed.
Theorem rom_read_triple ctx xs d value :
  RomFacts ctx d xs -> AguaL.ldc xs (regs d RAX)=AguaL.Ok value ->
  Triple (romReadCode ctx xs) (fun t=>t=d) (fun t=>ValueFrame emptyRegion d t value).
Proof.
  intros F E p h k t K C Same N; subst t.
  eapply rom_read_refines; [exact F|exact E|exact C|].
  replace (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S k)))) with (k+4)%nat by lia.
  apply N,checkedRead_frame.
Qed.
Theorem block_read_triple ctx w l d s value :
  SourceFacts ctx w l d s -> AguaL.ld8x8 (AguaL.heap l) s (regs d RAX)=AguaL.Ok value ->
  Triple (byteBlockCode ctx s) (fun t=>t=d) (fun t=>ValueFrame emptyRegion d t value).
Proof. intros F E p h k t K C Same N; subst t; eapply byte_block_refines; eauto. Qed.
Print Assumptions packed_read_triple.
End AguaLReadTriples.
