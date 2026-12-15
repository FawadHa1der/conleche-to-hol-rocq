(** On return to main, the first two instructions place the checker's
    RAX and RDX in the first two System V argument registers. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64ELFMainCall.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64ELFMainCall.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainMoves.

Definition moveValue := [B 72; B 137; B 199].
Definition moveStatus := [B 72; B 137; B 214].
Definition moves := moveValue ++ moveStatus.
Definition args d := setReg (setReg d RDI (regs d RAX)) RSI (regs d RDX).

Lemma decode_value p suffix :
  numericDecode p (moveValue ++ suffix) = Some (Mov64 (Reg RDI) (RM (Reg RAX)),3%nat).
Proof. reflexivity. Qed.

Lemma decode_status p suffix :
  numericDecode p (moveStatus ++ suffix) = Some (Mov64 (Reg RSI) (RM (Reg RDX)),3%nat).
Proof. reflexivity. Qed.

Lemma move_step p d xs dst src bits :
  (forall tail, numericDecode p (xs ++ tail) =
    Some (Mov64 (Reg dst) (RM (Reg src)),3%nat)) ->
  BytesAt (dmem d) p xs -> (List.length xs <= 15)%nat ->
  choose (numericExecute (State d p)) bits =
    Some (State (setReg d dst (regs d src)) (offset p 3),bits).
Proof.
  intros Decode Code Width.
  destruct (current_prefix 15 _ _ _ Code Width) as [tail Window].
  unfold numericExecute. cbn [machine pc]. rewrite Window, Decode.
  cbn [interp readOp]. rewrite readReg64, writeReg64. reflexivity.
Qed.

Lemma moved d p bits :
  BytesAt (dmem d) p moves ->
  drive numericExecute 2 (State d p) bits = Some (State (args d) (offset p 6),bits).
Proof.
  intro Code. destruct (bytes_split _ _ _ _ Code) as [First Second].
  pose proof (move_step p d moveValue RDI RAX bits (decode_value p) First
    ltac:(cbn [moveValue List.length]; lia)) as Move1.
  pose proof (move_step (offset p 3) (setReg d RDI (regs d RAX)) moveStatus RSI RDX bits
    (decode_status _) Second ltac:(cbn [moveStatus List.length]; lia)) as Move2.
  cbn [drive]. rewrite Move1, Move2, offset_add. reflexivity.
Qed.

Lemma drive_more tick n m :
  forall s bits t rest u last,
    drive tick n s bits = Some (t,rest) ->
    drive tick m t rest = Some (u,last) ->
    drive tick (n+m) s bits = Some (u,last).
Proof.
  induction n as [|n IH]; intros s bits t rest u last First Second.
  - cbn [drive] in First. injection First as Same More. now subst t rest.
  - cbn [drive] in First. cbn [Nat.add drive].
    destruct (choose (tick s) bits) as [[next tail]|]; [|discriminate].
    exact (IH _ _ _ _ _ _ First Second).
Qed.

Lemma return_moves bias steps initial bits final rest :
  drive numericExecute steps initial bits = Some (final,rest) ->
  pc final = returnPC bias ->
  BytesAt (dmem (machine final)) (returnPC bias) moves ->
  exists after, drive numericExecute (steps+2) initial bits = Some (after,rest) /\
    pc after = W (1499055 + bias) /\
    regs (machine after) RDI = regs (machine final) RAX /\
    regs (machine after) RSI = regs (machine final) RDX /\
    dmem (machine after) = dmem (machine final).
Proof.
  destruct final as [d p]. cbn [machine pc]. intros Run PC Loaded. subst p.
  exists (State (args d) (offset (returnPC bias) 6)).
  split; [exact (drive_more _ _ _ _ _ _ _ _ _ Run (moved _ _ _ Loaded))|].
  split; [|split; [reflexivity|split; reflexivity]].
  cbn [pc]. unfold offset, returnPC. rewrite U_W, W_add_mod.
  apply (f_equal W). change (1499049 + bias + 6 = 1499055 + bias). lia.
Qed.

End X64MainMoves.
Print Assumptions X64MainMoves.return_moves.
