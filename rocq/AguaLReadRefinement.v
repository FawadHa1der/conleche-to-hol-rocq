(** Source-to-instruction read refinement, derived from the concrete heap
    view. The payload premises are source L evaluations, not machine results. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Frames
  AguaL AguaLCompilerLoad AguaLCompilerRead AguaLArrayMemory AguaLHeapView AguaLCompileExpr.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Frames
  AguaLCompilerLoad AguaLCompilerRead AguaLArrayMemory AguaLHeapView AguaLCompileExpr.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLReadRefinement.
Theorem read_byte_refines p (h : Host p) k ctx w l d a ln bs value Q :
  ByteFacts ctx w l d a ->
  addr d ln=descriptor d (bytesLength ctx a) -> addr d bs=descriptor d (bytesBase ctx a) ->
  AguaL.ld8 (AguaL.heap l) a (regs d RAX)=AguaL.Ok value ->
  Segment p k (checkedReadCode Read8 ln bs) ->
  Eventually (hostExecutable h) Q (State
    (loaded64 d (Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a))) (byteBase w a) value)
    (addrOf h (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S k)))))) ->
  Eventually (hostExecutable h) Q (State d (addrOf h k)).
Proof.
  intros [Fit Len Base Data] AL AB Eval Code N.
  unfold AguaL.ld8,AguaL.mapResult,AguaL.checked in Eval.
  destruct (AguaL.getZ (AguaL.bytes (AguaL.heap l) a) (U (regs d RAX))) as [b|] eqn:E; [|discriminate].
  cbn [AguaL.bind] in Eval; inversion Eval; subst value.
  pose proof (@getZ_bound byte _ _ _ E) as Bound.
  eapply checkedReadCode_correct; [exact Code|rewrite AL; exact Len|rewrite AB; exact Base|lia|lia| |exact N].
  change (load 1 (dmem d) (W (U (byteBase w a)+1*U (regs d RAX)+0))=Some (UB b)).
  rewrite Z.mul_1_l,Z.add_0_r; eapply byte_array_read; eauto.
Qed.
Theorem read_word_refines p (h : Host p) k ctx w l d a ln bs value Q :
  WordFacts ctx w l d a ->
  addr d ln=descriptor d (wordsLength ctx a) -> addr d bs=descriptor d (wordsBase ctx a) ->
  AguaL.ld64 (AguaL.heap l) a (regs d RAX)=AguaL.Ok value ->
  Segment p k (checkedReadCode Read64 ln bs) ->
  Eventually (hostExecutable h) Q (State
    (loaded64 d (Z.of_nat (List.length (AguaL.words (AguaL.heap l) a))) (wordBase w a) value)
    (addrOf h (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S k)))))) ->
  Eventually (hostExecutable h) Q (State d (addrOf h k)).
Proof.
  intros [Fit Len Half Base Data] AL AB Eval Code N.
  unfold AguaL.ld64,AguaL.checked in Eval.
  destruct (AguaL.getZ (AguaL.words (AguaL.heap l) a) (U (regs d RAX))) as [v|] eqn:E; [|discriminate].
  inversion Eval; subst value. pose proof (@getZ_bound word _ _ _ E) as Bound.
  eapply checkedReadCode_correct with (z:=U v); [exact Code|rewrite AL; exact Len|rewrite AB; exact Base|unfold wordModulus in *; lia|lia| |].
  - change (load 8 (dmem d) (W (U (wordBase w a)+8*U (regs d RAX)+0))=Some (U v)).
    rewrite Z.add_0_r; eapply word_array_read; eauto.
  - rewrite W_U; exact N.
Qed.
Theorem read_half_refines p (h : Host p) k ctx w l d a ln bs high value Q :
  WordFacts ctx w l d a ->
  addr d ln=descriptor d (wordsLength ctx a) -> addr d bs=descriptor d (wordsBase ctx a) ->
  AguaL.mapResult (AguaL.half32b high) (AguaL.ld64 (AguaL.heap l) a (regs d RAX))=AguaL.Ok value ->
  Segment p k (checkedReadCode (ReadHalf high) ln bs) ->
  Eventually (hostExecutable h) Q (State
    (loaded64 d (Z.of_nat (List.length (AguaL.words (AguaL.heap l) a))) (wordBase w a) value)
    (addrOf h (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S k)))))) ->
  Eventually (hostExecutable h) Q (State d (addrOf h k)).
Proof.
  intros [Fit Len Half Base Data] AL AB Eval Code N.
  unfold AguaL.mapResult,AguaL.ld64,AguaL.checked in Eval.
  destruct (AguaL.getZ (AguaL.words (AguaL.heap l) a) (U (regs d RAX))) as [v|] eqn:E; [|discriminate].
  cbn [AguaL.bind] in Eval; inversion Eval; subst value.
  pose proof (@getZ_bound word _ _ _ E) as Bound.
  eapply checkedReadCode_correct with (z:=U (AguaL.half32b high v));
    [exact Code|rewrite AL; exact Len|rewrite AB; exact Base|unfold wordModulus in *; lia|lia|eapply word_half_read; eauto|].
  rewrite W_U; exact N.
Qed.
Theorem read_packed_refines p (h : Host p) k ctx w l d a ln bs value Q :
  WordFacts ctx w l d a ->
  addr d ln=descriptor d (halvesLength ctx a) -> addr d bs=descriptor d (wordsBase ctx a) ->
  AguaL.ld32 (AguaL.heap l) a (regs d RAX)=AguaL.Ok value ->
  Segment p k (checkedReadCode Read32 ln bs) ->
  Eventually (hostExecutable h) Q (State
    (loaded64 d (2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) a))) (wordBase w a) value)
    (addrOf h (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S k)))))) ->
  Eventually (hostExecutable h) Q (State d (addrOf h k)).
Proof.
  intros [Fit Len Half Base Data] AL AB Eval Code N.
  unfold AguaL.ld32,AguaL.checked in Eval.
  destruct (AguaL.getZ (AguaL.words (AguaL.heap l) a) (U (regs d RAX)/2)) as [v|] eqn:E; [|discriminate].
  cbn [AguaL.bind] in Eval; inversion Eval; subst value.
  pose proof (@getZ_bound word _ _ _ E) as Bound.
  pose proof (Z.div_mod (U (regs d RAX)) 2 ltac:(lia)) as Div.
  pose proof (Z.mod_pos_bound (U (regs d RAX)) 2 ltac:(lia)) as Rem.
  eapply checkedReadCode_correct with (z:=U (AguaL.half32 v (regs d RAX)));
    [exact Code|rewrite AL; exact Half|rewrite AB; exact Base|unfold wordModulus in *; lia|lia|eapply packed_word_read; eauto|].
  rewrite W_U; exact N.
Qed.
Print Assumptions read_packed_refines.
End AguaLReadRefinement.
