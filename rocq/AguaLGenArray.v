(** Source-array discharge for optimized byte and word load compilation. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame AguaL AguaLCompilerLeaf
  AguaLCompileExpr AguaLCompilerLoad AguaLCompilerRead AguaLArrayMemory AguaLHeapView AguaLExprFacts
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenLoad AguaLGenTableRead.
Import X64Words X64 X64Hoare X64RegFrame AguaLCompilerLeaf
  AguaLCompileExpr AguaLCompilerLoad AguaLCompilerRead AguaLArrayMemory AguaLHeapView AguaLExprFacts
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenLoad AguaLGenTableRead.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenArray.
Lemma slot_table_free A off : ~A R15 -> AddressFree A (slot R15 off).
Proof. intro H; split; [exact H|exact I]. Qed.
Theorem gen_byte_correct c w l a i : Correct c w l i -> Correct c w l (AguaL.Ld8 a i).
Proof.
  intros IH dst fr d value code G E P; cbn [AguaL.evalE] in E.
  destruct (AguaL.evalE i l) as [j|err] eqn:EI; [|discriminate].
  cbn [AguaL.bind] in E; unfold AguaL.ld8,AguaL.mapResult,AguaL.checked in E.
  destruct (AguaL.getZ (AguaL.bytes (AguaL.heap l) a) (U j)) as [b|] eqn:Read; [|discriminate].
  cbn [AguaL.bind] in E; inversion E; subst value.
  destruct (pre_source P) as [FI Array]; pose proof (pre_registers P) as SI.
  destruct Array as [Fit Len Base Data]. pose proof (@getZ_bound byte _ _ _ Read) as Bound.
  eapply genLd_correct with (isByte:=true);
    [exact IH|exact EI|exact P|exact FI|exact SI|apply slot_table_free; exact (pre_table_reg P)|
     apply slot_table_free; exact (pre_table_reg P)|exact Len|split; [lia|exact Fit]|exact (proj2 Bound)|exact Base| |exact G].
  change (load 1 (dmem d) (W (U (byteBase w a)+1*U j+0))=Some (U (W (UB b)))).
  rewrite Z.mul_1_l,Z.add_0_r,U_W,Z.mod_small by (pose proof (UB_range b); unfold wordModulus; lia).
  eapply byte_array_read; eauto.
Qed.
Theorem gen_word_correct c w l a i : Correct c w l i -> Correct c w l (AguaL.Ld64 a i).
Proof.
  intros IH dst fr d value code G E P; cbn [AguaL.evalE] in E.
  destruct (AguaL.evalE i l) as [j|err] eqn:EI; [|discriminate].
  cbn [AguaL.bind] in E; unfold AguaL.ld64,AguaL.checked in E.
  destruct (AguaL.getZ (AguaL.words (AguaL.heap l) (AguaL.tier0 a)) (U j)) as [v|] eqn:Read; [|discriminate].
  inversion E; subst value.
  destruct (pre_source P) as [FI Array]; pose proof (pre_registers P) as SI.
  destruct Array as [Fit Len Half Base Data]. pose proof (@getZ_bound word _ _ _ Read) as Bound.
  assert (Length : 0<=Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a)))<wordModulus)
    by (unfold wordModulus in *; lia).
  assert (Payload : load 8 (dmem d) (readAddress Read64 (wordBase w (AguaL.tier0 a)) j)=Some (U v)).
  { change (load 8 (dmem d) (W (U (wordBase w (AguaL.tier0 a))+8*U j+0))=Some (U v)).
    rewrite Z.add_0_r; eapply word_array_read; eauto. }
  cbn [gen] in G; destruct (tableWords c (AguaL.tier0 a)) as [off|] eqn:Table.
  - eapply genLdT_correct;
      [exact IH|exact EI|exact P|exact FI|exact SI|apply slot_table_free; exact (pre_table_reg P)|
       exact Len|exact Length|exact (proj2 Bound)|exact (pre_relative P _ Table)|exact Payload|exact G].
  - eapply genLd_correct with (isByte:=false);
      [exact IH|exact EI|exact P|exact FI|exact SI|apply slot_table_free; exact (pre_table_reg P)|
       apply slot_table_free; exact (pre_table_reg P)|exact Len|exact Length|exact (proj2 Bound)|exact Base|exact Payload|exact G].
Qed.
Print Assumptions gen_word_correct.
End AguaLGenArray.
