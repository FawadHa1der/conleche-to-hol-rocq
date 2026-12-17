(** Use the proved fuel value and existing stack capacity to perform the
    first string call. Retain the full source heap relation and the
    caller's frame slots, shifted by one for the return word. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64FullFrame
  X64CallHoare X64CheckerCallBytes X64RomNamesHead X64RomNameBytes X64RomNameDispatch
  X64RomBlock X64RomBlockOps X64RomParentSteps X64RomCommitRun X64RomCommitSource
  X64RomStringCallBytes X64NanonResumeNumeric X64ExecutionBound X64NumericExecution
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalCallPush.
Import X64Words X64 X64Memory X64MemoryFrames X64FullFrame
  X64CallHoare X64CheckerCallBytes X64RomNamesHead X64RomNameBytes X64RomNameDispatch
  X64RomBlock X64RomBlockOps X64RomParentSteps X64RomCommitRun X64RomCommitSource
  X64RomStringCallBytes X64NanonResumeNumeric X64ExecutionBound X64NumericExecution
  AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalCallPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomStringCallRun.
Local Lemma done (Q : state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque resume load X64.store.

Definition stringEntry b d := State (callState (burned d) (returnPC b)) (nstrPC b).

Lemma string_call_step b d (Q : state -> Prop) :
  BlockImage stringCallBlock b (dmem d) ->
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  Q (State (callState d (returnPC b)) (nstrPC b)) ->
  resume 1 Q (State d (romNameOffset b 801)).
Proof.
  intros Image Own Next.
  eapply (block_step d (op_801 b) Image). cbn [interp].
  exact (call_write (resume 0 Q) d (returnPC b) (nstrPC b) Own (done Q _ Next)).
Qed.

Lemma string_steps b d (Q : state -> Prop) :
  BlockImage stringCallBlock b (dmem d) -> 0 < U (regs d R14) ->
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  Q (stringEntry b d) ->
  resume 3 Q (State d (romNameOffset b 791)).
Proof.
  intros Image Fuel Own Next.
  eapply (block_step d (op_791 b) Image).
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  assert (Flag : test CB (status (burned d)) = false).
  { rewrite empty_carry. apply Z.eqb_neq. lia. }
  exact (fall (burned d) (op_795 b) Image Flag
    (string_call_step b (burned d) Q Image Own Next)).
Qed.

Record StringEntryResult b G input pins origin v : Prop := {
  se_pc : pc v = nstrPC b;
  se_prior : exists u, CommitResult b G input pins origin u /\
    v = stringEntry b (machine u) /\
    (forall j value, (j <= 14)%nat -> NameSlot (machine u) j value ->
      NameSlot (machine v) (Datatypes.S j) value);
  se_mem : MemRel G (advancedHeap input pins) (dmem (machine v));
  se_bounds : FrameBounds G (machine v) 0;
  se_space : U (regs (machine v) RSP) - Z.of_nat (stackLow G) = 1073741536;
  se_table : U (regs (machine v) R15) = Z.of_nat (tableAddress G);
  se_fuel : U (regs (machine v) R14) = 4611686018427366515;
  se_parent : regs (machine v) RDI = W 0;
  se_pointer : regs (machine v) R8 = W 0;
  se_size : regs (machine v) R9 = W 2;
  se_ret : load 8 (dmem (machine v)) (regs (machine v) RSP) = Some (U (returnPC b))
}.

Theorem read_string_call b G input pins origin u :
  LayoutOk G -> CommitResult b G input pins origin u ->
  U (regs (machine u) RSP) - Z.of_nat (stackLow G) = 1073741544 ->
  BlockImage stringCallBlock b (dmem (machine u)) ->
  forall bits, exists v rest, drive numericExecute 3 u bits = Some (v,rest) /\
    StringEntryResult b G input pins origin v /\
    (forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine v) q = dmem (machine u) q).
Proof.
  intros Layout Prior Space Image bits.
  pose (d := machine u).
  pose proof (cm_mem _ _ _ _ _ _ Prior) as M.
  pose proof (cm_bounds _ _ _ _ _ _ Prior) as Bounds.
  pose proof (cm_fuel _ _ _ _ _ _ Prior) as Fuel.
  assert (Positive : 0 < U (regs d R14)) by (unfold d; rewrite Fuel; lia).
  assert (Room : CallRoom G d) by (unfold CallRoom, d; lia).
  pose proof (@call_owned G _ d 14 Layout M Bounds Room) as Own.
  pose (out := stringEntry b d).
  pose (Q := fun z => z = out).
  assert (Run : resume 3 Q u).
  { refine (resume_at_pc 3 Q u _ (cm_pc _ _ _ _ _ _ Prior) _).
    exact (string_steps b d Q Image Positive Own eq_refl). }
  destruct (runs _ _ _ Run bits) as [v [rest [Exec Final]]].
  change (v = out) in Final. subst v.
  destruct (@physical_call_push G _ (burned d) 14 (returnPC b) Layout M Bounds Room)
    as [Pushed Stack].
  exists out,rest. split; [exact Exec|]. split.
  - constructor; cbn [out stringEntry pc machine].
    + reflexivity.
    + exists u. split; [exact Prior|]. split; [reflexivity|].
      intros j value J Read.
      exact (reader_call_slot (burned d) (returnPC b) j value J Read).
    + exact Pushed.
    + exact Stack.
    + rewrite call_stack. change (U (callSP d) - Z.of_nat (stackLow G) = 1073741536).
      rewrite (@call_sp_unsigned G d Room). unfold d. lia.
    + exact (cm_table _ _ _ _ _ _ Prior).
    + rewrite call_register by discriminate. rewrite (burned_positive_value d Positive).
      unfold d. rewrite Fuel. reflexivity.
    + exact (cm_parent _ _ _ _ _ _ Prior).
    + exact (cm_pointer _ _ _ _ _ _ Prior).
    + exact (cm_size _ _ _ _ _ _ Prior).
    + apply call_return_word.
  - intros q Off. exact (full_memory (call_effects (burned d) (returnPC b)) q
      (fun Hit => Off (@call_region_stack G (burned d) 14 Bounds Room q Hit))).
Qed.
End X64RomStringCallRun.
