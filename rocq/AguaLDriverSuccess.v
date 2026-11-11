(** The driver's zero-status test excludes every machine resource exit
    and every source error. It yields the actual successful source heap,
    not merely an unchecked assumption about the first return value. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLTable AguaLCompileContext
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLCompilerOutcome.
Import ListNotations X64Words X64 AguaLTable AguaLCompileContext
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLCompilerOutcome.
Unset Implicit Arguments.
Module AguaLDriverSuccess.
Lemma driver_status_distinct : W 0<>W 1 /\ W 0<>W 2.
Proof.
  split; intro Same; apply (f_equal U) in Same; vm_compute in Same; discriminate.
Qed.
Theorem driver_successful_result G r d : ProgramOutcome G r d -> regs d RDX=W 0 ->
  exists vs m,r=AguaL.Ok (vs,m) /\ ProgramResults G vs d /\ MemRel G m (dmem d).
Proof.
  intros [Resource|Outcome] Status.
  - destruct driver_status_distinct as [Different _]; exfalso; apply Different; congruence.
  - destruct r as [[vs m]|err].
    + exists vs,m; split; [reflexivity|exact (proj2 Outcome)].
    + destruct err; cbn [OutcomeRel] in Outcome; try contradiction;
        destruct Outcome as [Error _]; destruct driver_status_distinct as [_ Different];
        exfalso; apply Different; congruence.
Qed.
Theorem driver_successful_word G r d : (0<nres (layoutTable G))%nat ->
  ProgramOutcome G r d -> regs d RDX=W 0 ->
  exists vs m,r=AguaL.Ok (vs,m) /\ regs d RAX=hd (W 0) vs /\ MemRel G m (dmem d).
Proof.
  intros Results Outcome Status; destruct (driver_successful_result G r d Outcome Status) as [vs [m [Run [[Count Values] Memory]]]].
  exists vs,m; split; [exact Run|split; [|exact Memory]].
  specialize (Values 0%nat Results); destruct vs; exact Values.
Qed.
Print Assumptions driver_successful_word.
End AguaLDriverSuccess.
