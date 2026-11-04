(** Exact success-path loadRes zero-padding preserves all results already
    returned by the entry, including arbitrary table-backed result arity. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaLCompileContext AguaLCompileValues AguaLResultRegisters AguaLResultsContract AguaLLoadResults.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaLCompileContext AguaLCompileValues AguaLResultRegisters AguaLResultsContract AguaLLoadResults.
Set Implicit Arguments.
Module AguaLTrampolineResults.
Theorem result_prefix_preserved c d u first count limit i v : (i<first)%nat -> (first+count<=limit)%nat ->
  ResultLayout c d 0 limit -> FullFrame (resultRegisters first count) (resultMemory c d first count) d u ->
  ResultAt c d i v -> ResultAt c u i v.
Proof.
  intros Before End Layout Frame Value; unfold ResultAt in *; destruct (i<?maxRes)%nat eqn:Small.
  - apply Nat.ltb_lt in Small; rewrite (full_regs Frame (resReg i)); [exact Value|].
    intros [CX|[j [Range [JSmall Eq]]]].
    + unfold oneReg in CX; destruct (resReg_reserved i) as [_ [_ [_ [Other _]]]]; contradiction.
    + assert (i=j) by (apply resReg_distinct; assumption); lia.
  - apply Nat.ltb_ge in Small; rewrite (result_addr_frame c _ Frame (proj2 (result_registers_reserved first count))).
    replace (load 8 (dmem u) (resultAddr c d i)) with (load 8 (dmem d) (resultAddr c d i)); [exact Value|].
    symmetry; apply load_ext; intros b B; apply (full_memory Frame); intros [j [Range [Big Region]]].
    eapply (@result_disjoint c d 0 limit Layout j i); [lia|lia|lia|exact B|exact Region].
Qed.
Theorem pad_results_correct c d vs first limit : (List.length vs<=first<=limit)%nat -> ResultLayout c d 0 limit ->
  (forall i,(i<first)%nat -> ResultAt c d i (nth i vs (W 0))) ->
  Triple (loadRes c 0 first (limit-first)) (fun u=>u=d)
    (fun u=>FullFrame (resultRegisters first (limit-first)) (resultMemory c d first (limit-first)) d u /\
      forall i,(i<limit)%nat -> ResultAt c u i (nth i vs (W 0))).
Proof.
  intros [Size Count] Layout Values.
  assert (Pre:LoadResultsPre c d [] limit).
  { split; [intros j v H; destruct j; discriminate|exact Layout]. }
  eapply triple_weaken; [intros u Eq; exact Eq| |exact (@loadRes_correct (limit-first) c d [] limit first ltac:(lia) Pre)].
  intros u Loaded; split; [exact (results_frame Loaded)|].
  intros i I; destruct (Nat.lt_ge_cases i first) as [Before|After].
  - eapply result_prefix_preserved with (count:=limit-first) (limit:=limit); [exact Before|lia|exact Layout|exact (results_frame Loaded)|apply Values,Before].
  - pose proof (results_values Loaded (j:=i) ltac:(lia)) as Value.
    rewrite nth_overflow by lia; destruct i; exact Value.
Qed.
Print Assumptions pad_results_correct.
End AguaLTrampolineResults.
