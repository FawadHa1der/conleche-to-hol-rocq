(** Failure of either eight-byte bounds check follows the generated error
    edge. The subtraction executes only when the length is at least eight. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64ExitHoare
  AguaL AguaLCompileExpr AguaLCompilerCmp AguaLCompilerBool AguaLHeapView AguaLRomRead AguaLBlockRead AguaLErrorFacts.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64ExitHoare
  AguaLCompileExpr AguaLCompilerCmp AguaLCompilerBool AguaLHeapView AguaLRomRead AguaLBlockRead AguaLErrorFacts.
Open Scope string_scope.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLBlockErrors.
Lemma min_check_true d n : 0<=n<8 -> test CB (status (minCompared d n))=true.
Proof.
  intro B; change (test CB (subFlags (W n) (W 8) (sub (W n) (W 8)))=true).
  rewrite cmp_unsigned_below,U_W; change ((n mod wordModulus<?8)=true).
  rewrite Z.mod_small by (unfold wordModulus; lia); apply Z.ltb_lt; lia.
Qed.
Lemma range_check_true d n : 8<=n<wordModulus -> n<U (regs d RAX)+8 ->
  test CA (status (rangeCompared d n))=true.
Proof.
  intros N I; change (test (negCC (cmpCC AguaL.Ule))
    (subFlags (regs d RAX) (remaining n) (sub (regs d RAX) (remaining n)))=true).
  rewrite test_negCC,cmpCC_correct; cbn [AguaL.evalCmp]; rewrite remaining_unsigned by exact N.
  apply Bool.negb_true_iff,Z.leb_gt; lia.
Qed.
Theorem byte_block_exits ctx w l d s err : SourceFacts ctx w l d s ->
  AguaL.ld8x8 (AguaL.heap l) s (regs d RAX)=AguaL.Error err ->
  Exits (byteBlockCode ctx s) "ca_error" (fun t=>t=d).
Proof.
  intros Facts Eval p h k t K Code Same N; subst t.
  pose proof (@block_error (AguaL.heap l) s (regs d RAX) err Eval) as Bound; destruct (@source_parts ctx w l d s Facts) as [Fit Data].
  change (sourceLength l s<U (regs d RAX)+8) in Bound.
  unfold byteBlockCode in Code.
  eapply srcLen_correct; [exact Facts|eapply segment_app_left; exact Code|reflexivity|].
  intros t E; subst t; cbn [List.length]; replace (k+1)%nat with (Datatypes.S k) by lia.
  eapply ev_min_compare; [eapply segment_instruction; exact (segment_tail Code)|].
  destruct (Z_lt_ge_dec (sourceLength l s) 8) as [Small|Enough].
  - eapply ev_branch; [eapply segment_instruction; exact (segment_tail (segment_tail Code))|].
    cbn [machine]; rewrite min_check_true by (unfold sourceLength in *; lia); apply N; exact I.
  - assert (Len : 8<=sourceLength l s<wordModulus) by lia.
    eapply ev_min_branch; [eapply segment_instruction; exact (segment_tail (segment_tail Code))|exact Len|].
    eapply ev_length_sub; [eapply segment_instruction; exact (segment_tail (segment_tail (segment_tail Code)))|].
    eapply ev_range_compare; [eapply segment_instruction; exact (segment_tail (segment_tail (segment_tail (segment_tail Code))))|].
    eapply ev_branch; [eapply segment_instruction; exact (segment_tail (segment_tail (segment_tail (segment_tail (segment_tail Code)))))|].
    cbn [machine]; rewrite range_check_true by assumption; apply N; exact I.
Qed.
Print Assumptions byte_block_exits.
End AguaLBlockErrors.
