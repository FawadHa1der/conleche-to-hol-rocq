(** Compose with the live pre-RET frame. An fstat failure does not read
    the result buffer. On success the actual mode and size loads decide
    between the same fallback and the first mmap request. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CallHoare X64ExecutionBound
  X64MainMoves X64PrintGuard X64ELFMapping X64OutputExecution X64OutputSteps X64OutputFrame X64OutputCalls
  X64OutputReturn X64CallerSelect X64MainTest32 X64MainFstat X64MainOpenReturn
  X64MainMapDecode X64MainMapFlags X64MainMapGuard X64MainMapCall
  AguaLGenLea AguaLPhysicalLayout AguaLPhysicalMemory AguaLStackFrames.
Import X64Words X64 X64Memory X64CallHoare X64ExecutionBound X64MainMoves X64PrintGuard
  X64ELFMapping X64OutputExecution X64OutputSteps X64OutputFrame X64OutputCalls X64OutputReturn X64CallerSelect
  X64MainTest32 X64MainFstat X64MainOpenReturn X64MainMapDecode X64MainMapFlags
  X64MainMapGuard X64MainMapCall AguaLGenLea AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLStackFrames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainMapRoute.

Definition Fields sp m mode size :=
  load 4 m (address (sp+72)) = Some mode /\
  load 8 m (address (sp+96)) = Some (U size).

Definition Fallback f b sp jobs path desc m d :=
  regs d RBP = desc /\ regs d R12 = path /\ regs d RSP = address (sp+8) /\
  load 8 (dmem d) (address (sp+40)) = Some (U jobs) /\
  dmem d = m /\ ImageAt f b (dmem d) /\ Ready d.

Local Opaque W U add sub load store mapExecute.

Lemma stack_slot sp d : regs d RSP = address (sp+8) -> callSP d = address sp.
Proof.
  intro Stack. unfold callSP. rewrite Stack.
  replace (address (sp+8)) with (add (address sp) (W 8)).
  - apply add_sub_restore.
  - unfold address. rewrite W_add_W. apply (f_equal W). lia.
Qed.

Lemma fields_at sp d mode size :
  regs d RSP = address (sp+8) -> Fields sp (dmem d) mode size ->
  ModeAt d mode /\ Slot d 88 size.
Proof.
  intros SP [Mode Length]. unfold ModeAt, Slot. rewrite SP, !address_offset.
  replace (sp+8+64)%nat with (sp+72)%nat by lia.
  replace (sp+8+88)%nat with (sp+96)%nat by lia. exact (conj Mode Length).
Qed.

Lemma kept d mode size bits :
  let next := guardData d mode size bits in
  regs next RBP = regs d RBP /\ regs next R12 = regs d R12 /\
  regs next R14 = size /\ regs next RSP = regs d RSP /\ dmem next = dmem d.
Proof.
  cbn zeta. unfold guardData, decision, cmpLow, combined, andBytes, marked,
    sizeResult, sizeFlags, modeResult, setCondition, putLow, modeChecked,
    cmpAccumulator, modeMasked, andMemory, maskReady, narrowResult.
  cbn [regs dmem setReg setFlags]. repeat split; reflexivity.
Qed.

Theorem route f b sp jobs path desc sent stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  FileAt f 1494282 statText -> FileAt f 1494313 mapText ->
  FstatRequest f b sp jobs path desc sent -> FstatFrame b sp sent stop p ->
  (low stop RAX <> 0 ->
    exists out, drive mapExecute 3 (State stop p) bits =
      Some (State out (site b 1498498),skip bits) /\
      Fallback f b sp jobs path desc (dmem stop) out) /\
  (low stop RAX = 0 -> forall mode size, Fields sp (dmem stop) mode size ->
    let rest := rest3 (skip bits) in
    (eligible mode size = false ->
      exists out, drive mapExecute 13 (State stop p) bits =
        Some (State out (site b 1498498),rest) /\
        Fallback f b sp jobs path desc (dmem stop) out /\ regs out R14 = size) /\
    (eligible mode size = true ->
      exists out, drive mapExecute 20 (State stop p) bits =
        Some (State out (site b 2633344),skip (skip rest)) /\
        MapRequest f b sp jobs path desc size out /\
        dmem out = store 8 (dmem stop) (address sp) (U (site b 1498470)))).
Proof.
  intros Low Above Fit Text Code Request Service.
  destruct (stat_return f b sp jobs path desc sent stop p bits Text Request Service)
    as (Ret & BP & Path & Stack & Jobs & Mem & Image & Free).
  set (start := testedResult (retData stop) bits).
  pose proof (lift_argv _ _ _ _ Ret) as Return.
  split.
  - intro Error. rewrite (proj2 (Z.eqb_neq _ _) Error) in Return.
    exists start. split; [exact Return|].
    exact (conj BP (conj Path (conj Stack (conj Jobs (conj Mem (conj Image Free)))))).
  - intros Ok mode size Result rest. rewrite (proj2 (Z.eqb_eq _ _) Ok) in Return.
    rewrite <- Mem in Result.
    destruct (fields_at sp start mode size Stack Result) as [Mode Length].
    pose proof (map_loaded _ _ _ Image Code) as Loaded.
    pose proof (X64MainMapGuard.guard b start (skip bits) mode size Loaded Mode Length) as Test.
    pose proof (X64MainMoves.drive_more mapExecute 3 10 _ _ _ _ _ _ Return Test) as Run.
    set (next := guardData start mode size (skip bits)).
    destruct (kept start mode size (skip bits)) as (BP1 & Path1 & Size & Stack1 & Mem1).
    assert (Stack2 : regs next RSP = address (sp+8)) by exact (eq_trans Stack1 Stack).
    assert (Live : Ready next).
    { unfold Ready, callSP. unfold next. rewrite Mem1, Stack1. exact Free. }
    assert (After : ImageAt f b (dmem next)).
    { unfold next. rewrite Mem1. exact Image. }
    assert (Saved : load 8 (dmem next) (address (sp+40)) = Some (U jobs)).
    { unfold next. rewrite Mem1. exact Jobs. }
    split.
    + intro No. rewrite No in Run.
      exists next. split; [exact Run|]. split; [|exact Size].
      split; [exact (eq_trans BP1 BP)|]. split; [exact (eq_trans Path1 Path)|].
      split; [exact Stack2|]. split; [exact Saved|]. split; [exact (eq_trans Mem1 Mem)|].
      exact (conj After Live).
    + intro Yes. rewrite Yes in Run.
      destruct (X64MainMapCall.send f b sp jobs path desc size next rest
        Low Above Fit After (map_loaded _ _ _ After Code) Live (stack_slot sp next Stack2)
        (eq_trans BP1 BP) (eq_trans Path1 Path) Size Saved) as (out & Call & Sent & Stored).
      exists out. split; [exact (X64MainMoves.drive_more mapExecute 13 7 _ _ _ _ _ _ Run Call)|].
      split; [exact Sent|]. rewrite Stored.
      assert (Same : dmem next = dmem stop) by exact (eq_trans Mem1 Mem).
      now rewrite Same.
Qed.

End X64MainMapRoute.
Print Assumptions X64MainMapRoute.route.
