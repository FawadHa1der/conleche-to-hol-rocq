(** Structural refinement of exact loadRes for any result count. Source
    stack words and earlier results survive all later result writes, proved
    from finite table/stack separation and the concrete memory frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Hoare X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaLGenContract AguaLCompileContext AguaLCompileValues AguaLResultRegisters AguaLResultsContract AguaLLoadResultStep.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Hoare X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaLGenContract AguaLCompileContext AguaLCompileValues AguaLResultRegisters AguaLResultsContract AguaLLoadResultStep.
Set Implicit Arguments.
Module AguaLLoadResults.
Lemma result_head_preserved c d t i n k limit v : (i+Datatypes.S n<=limit)%nat -> ResultLayout c d k limit ->
  FullFrame (resultRegisters (i+1) n) (resultMemory c d (i+1) n) d t -> ResultAt c d i v -> ResultAt c t i v.
Proof.
  intros Bound Layout F Value; unfold ResultAt in *; destruct (i<?maxRes)%nat eqn:Small.
  - apply Nat.ltb_lt in Small; rewrite (full_regs F (resReg i)); [exact Value|].
    intros [CX|[j [J [JSmall Eq]]]].
    + unfold oneReg in CX; destruct (resReg_reserved i) as [_ [_ [_ [Not _]]]]; contradiction.
    + assert (i=j) by (apply resReg_distinct; [exact Small|exact JSmall|exact Eq]); lia.
  - apply Nat.ltb_ge in Small; rewrite (result_addr_frame c _ F (proj2 (result_registers_reserved (i+1) n))).
    replace (load 8 (dmem t) (resultAddr c d i)) with (load 8 (dmem d) (resultAddr c d i)); [exact Value|].
    symmetry; apply load_ext; intros b B; apply (full_memory F); intros [j [J [Big R]]].
    eapply (@result_disjoint c d k limit Layout j i); [lia|lia|lia|exact B|exact R].
Qed.
Theorem loadRes_correct n : forall c d vs limit i,(i+n<=limit)%nat -> LoadResultsPre c d vs limit ->
  Triple (loadRes c (List.length vs) i n) (fun t=>t=d) (fun t=>LoadResultsResult c d vs i n t).
Proof.
  induction n as [|n IH]; intros c d vs limit i Bound P.
  - cbn [loadRes]; eapply triple_weaken with (Q:=fun t=>t=d); [intros t Eq; exact Eq| |apply triple_nil].
    intros t Eq; subst t; constructor; [apply full_refl|intros j J; lia].
  - rewrite loadRes_factor; eapply triple_bind with
      (Q:=fun t=>(FullFrame (resultRegisters i 1) (resultMemory c d i 1) d t /\ ResultAt c t i (nth i vs (W 0))) /\ Keeps d t).
    + eapply triple_keeps with (P:=fun t=>t=d); [reflexivity|eapply loadResultOne_correct with (limit:=limit); [lia|exact P]].
    + intros ds [[F Value] K]; assert (Next : LoadResultsPre c ds vs limit).
      { eapply result_pre_frame; [|exact P|exact F|exact K]; lia. }
      eapply triple_weaken; [intros t Eq; exact Eq| |eapply IH; [|exact Next]; lia].
      intros t Rest; constructor.
      * eapply result_frame_tail; [exact F|exact (results_frame Rest)].
      * intros j J; destruct (Nat.eq_dec j i) as [Eq|Different].
        -- subst j; eapply result_head_preserved; [exact Bound|exact (proj2 Next)|exact (results_frame Rest)|exact Value].
        -- apply (results_values Rest); lia.
Qed.
Print Assumptions loadRes_correct.
End AguaLLoadResults.
