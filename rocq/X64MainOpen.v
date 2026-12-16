(** The common filename path. The actual MOV reads the pointer from the
    current argv position, then main sets the three ABI arguments to open. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CallHoare X64SetupStoreBytes
  X64ExecutionBound X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps
  X64OutputFrame X64OutputCalls X64OutputPaths X64MainDec32 X64MainStrtol
  AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64CallHoare X64SetupStoreBytes
  X64ExecutionBound X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps
  X64OutputFrame X64OutputCalls X64OutputPaths X64MainDec32 X64MainStrtol
  AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainOpen.

Definition openArgs d path (bits : Bits) :=
  let v := setReg d R12 path in
  let p := setReg v RDI (regs v R12) in
  zeroState (narrowResult p RSI 0 (bits 0%nat)) (skip bits).

Definition openCall b d path bits := callState (openArgs d path bits) (site b 1498378).

Definition OpenRequest f b sp jobs path out :=
  regs out RDI = path /\ regs out RSI = W 0 /\ regs out RAX = W 0 /\
  regs out R12 = path /\ regs out RBX = jobs /\ regs out RSP = address sp /\
  load 8 (dmem out) (regs out RSP) = Some (U (site b 1498378)) /\
  ImageAt f b (dmem out).

Local Opaque W U.

Lemma read_path b d bits path :
  load 8 (dmem d) (offset (regs d R14) 8) = Some (U path) ->
  BytesAt (dmem d) (site b 1498362) loadPath ->
  Step b 1498362 d bits 1498366 (setReg d R12 path) bits.
Proof.
  intros Read Code. refine (regular_step b 1498362 1498366 d bits loadPath
    (Mov64 (Reg R12) (RM (Mem (Addr R14 None 8)))) 4 _ _
    ltac:(cbn [loadPath List.length]; lia) eq_refl ltac:(intro; reflexivity) _ Code).
  intro. cbn [interp readOp readRM]. unfold readMem.
  assert (At : addr d (Addr R14 None 8) = offset (regs d R14) 8).
  { unfold addr, offset. cbn [base displacement index]. now rewrite Z.add_0_r. }
  rewrite At, Read, W_U, writeReg64. reflexivity.
Qed.

Local Opaque load store argvExecute.

Lemma open_call b d path bits :
  PathAt (dmem d) b -> Ready d ->
  load 8 (dmem d) (offset (regs d R14) 8) = Some (U path) ->
  drive argvExecute 5 (State d (site b 1498362)) bits =
    Some (State (openCall b d path bits) (site b 2633312),skip (skip bits)).
Proof.
  intros Code Space Word.
  set (v := setReg d R12 path).
  set (p := setReg v RDI (regs v R12)).
  set (z := narrowResult p RSI 0 (bits 0%nat)).
  pose proof (read_path b d bits path Word
    (subbytes _ b 1498336 pathText 26 loadPath eq_refl Code)) as Read.
  pose proof (move64 b 1498366 1498369 v bits passPath RDI R12 eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498336 pathText 30 passPath eq_refl Code)
    ltac:(cbn [passPath List.length]; lia)) as Pass.
  pose proof (extra_step b 1498369 1498371 p bits readOnly (Zero32 RSI) 2 z (skip bits)
    ltac:(cbn [readOnly List.length]; lia) eq_refl ltac:(intro; reflexivity)
    ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498336 pathText 33 readOnly eq_refl Code)) as FlagStep.
  pose proof (clear_step b 1498371 1498373 z (skip bits) eq_refl
    (subbytes _ b 1498336 pathText 35 noVector eq_refl Code)) as Vectors.
  pose proof (direct_call b 1498373 1498378 2633312 1134934 (openArgs d path bits)
    (skip (skip bits)) openDisp eq_refl eq_refl eq_refl eq_refl Space
    (subbytes _ b 1498336 pathText 37 (B 232 :: openDisp) eq_refl Code)) as Call.
  apply lift_scalar.
  refine (link _ _ _ _ _ _ _ 4 _ _ Read _).
  refine (link _ _ _ _ _ _ _ 3 _ _ Pass _).
  refine (link _ _ _ _ _ _ _ 2 _ _ FlagStep _).
  refine (link _ _ _ _ _ _ _ 1 _ _ Vectors _).
  exact (link _ _ _ _ _ _ _ 0 _ _ Call eq_refl).
Qed.

Theorem send f b sp d bits jobs path :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+8) < wordModulus ->
  ImageAt f b (dmem d) -> PathAt (dmem d) b -> Ready d -> callSP d = address sp ->
  regs d RBX = jobs -> load 8 (dmem d) (offset (regs d R14) 8) = Some (U path) ->
  exists out,
    drive argvExecute 5 (State d (site b 1498362)) bits =
      Some (State out (site b 2633312),skip (skip bits)) /\
    OpenRequest f b sp jobs path out /\
    dmem out = store 8 (dmem d) (address sp) (U (site b 1498378)).
Proof.
  intros Low Above Fit Image Code Free Slot Jobs Read.
  assert (Mem : dmem (openCall b d path bits) =
    store 8 (dmem d) (address sp) (U (site b 1498378))) by (rewrite <- Slot; reflexivity).
  exists (openCall b d path bits). split; [exact (open_call b d path bits Code Free Read)|].
  split; [|exact Mem]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [|split].
  - unfold openCall. rewrite call_register by discriminate.
    unfold openArgs, zeroState, narrowResult. cbn [regs setReg setFlags].
    rewrite !putReg_other by discriminate. exact Jobs.
  - unfold openCall. rewrite call_stack. exact Slot.
  - split; [exact (@call_return_word (openArgs d path bits) (site b 1498378))|].
    rewrite Mem. exact (keep_store f b _ sp _ Low Above Fit Image).
Qed.

End X64MainOpen.
Print Assumptions X64MainOpen.send.
