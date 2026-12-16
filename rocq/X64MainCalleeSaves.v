(** Decode the caller's actual POP instructions against the bytes
    built by savedWords. No equality is assumed between the checker's
    current registers and the six words saved by main. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound
  X64ELFMainCall X64MainMoves X64MainTail AguaLGenLea AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLELFCallerStack.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound
  X64ELFMainCall X64MainMoves X64MainTail AguaLGenLea AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLELFCallerStack.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainCalleeSaves.

Definition Nonvolatile (rs : registers) d :=
  regs d RBX = rs RBX /\ regs d R12 = rs R12 /\ regs d R13 = rs R13 /\
  regs d R14 = rs R14 /\ regs d R15 = rs R15 /\ regs d RBP = rs RBP.

Definition piece := (reg * list byte)%type.
Definition pops : list piece :=
  [(RBX,bx); (R12,r12); (R13,r13); (R14,r14); (R15,r15); (RBP,bp)].

Definition good (x : piece) :=
  fst x <> RSP /\ (List.length (snd x) <= 15)%nat /\
  forall p suffix, numericDecode p (snd x ++ suffix) =
    Some (Pop (Reg (fst x)),List.length (snd x)).

Lemma decoded : Forall good pops.
Proof.
  unfold pops. repeat (apply Forall_cons; [unfold good; cbn [fst snd];
    split; [discriminate|]; split; [cbn [bx r12 r13 r14 r15 bp List.length]; lia|];
    intros; reflexivity|]). apply Forall_nil.
Qed.

Fixpoint encodings (xs : list piece) : list byte :=
  match xs with
  | [] => tailJump
  | (_,code)::rest => code ++ encodings rest
  end.

Fixpoint stackImage (rs : registers) (xs : list piece) : list byte :=
  match xs with
  | [] => []
  | (r,_)::rest => savedWord (rs r) ++ stackImage rs rest
  end.

Definition popped (rs : registers) d r :=
  setReg (setReg d RSP (offset (regs d RSP) 8)) r (rs r).
Fixpoint reload (rs : registers) (d : data) (xs : list piece) : data :=
  match xs with
  | [] => d
  | (r,_)::rest => reload rs (popped rs d r) rest
  end.

Local Opaque W U offset numericExecute choose.
Lemma read_saved m p v :
  BytesAt m p (savedWord v) -> load 8 m p = Some (U v).
Proof.
  intro Bytes.
  assert (Cells : forall j, (j < 8)%nat -> m (offset p j) = Some (byteAt j (U v))).
  { intros j J. apply Bytes. unfold savedWord.
    rewrite nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt j 8) J). reflexivity. }
  rewrite (@load_cells 8 m p (U v) Cells).
  change (Some (U v mod wordModulus) = Some (U v)).
  now rewrite Z.mod_small by apply U_range.
Qed.

Local Transparent offset numericExecute choose.
Lemma pop_value (rs : registers) d r p code bits :
  good (r,code) -> BytesAt (dmem d) p code ->
  BytesAt (dmem d) (regs d RSP) (savedWord (rs r)) ->
  choose (numericExecute (State d p)) bits =
    Some (State (popped rs d r) (offset p (List.length code)),bits).
Proof.
  unfold good. cbn [fst snd]. intros (_ & Width & Decode) Code Data.
  destruct (current_prefix 15 _ _ _ Code Width) as [suffix Window].
  unfold numericExecute. cbn [machine pc]. rewrite Window,Decode.
  cbn [interp]. unfold readMem. rewrite (read_saved _ _ _ Data),writeReg64,W_U.
  assert (Eight : add (regs d RSP) (W 8) = offset (regs d RSP) 8).
  { unfold add,offset. rewrite U_W. reflexivity. }
  rewrite Eight. reflexivity.
Qed.

Local Opaque offset numericExecute choose.
Lemma pop_stack rs d r : r <> RSP ->
  regs (popped rs d r) RSP = offset (regs d RSP) 8.
Proof.
  intro Other. unfold popped. cbn [regs setReg].
  rewrite putReg_other by congruence. apply putReg_same.
Qed.

(** Execute a sequence of verified POPs and the tail JMP. The next
    word and the next opcode come from independent byte prefixes. *)
Lemma run_pops xs rs d p bits :
  Forall good xs -> BytesAt (dmem d) p (encodings xs) ->
  BytesAt (dmem d) (regs d RSP) (stackImage rs xs) ->
  drive numericExecute (Datatypes.S (List.length xs)) (State d p) bits =
    Some (State (reload rs d xs)
      (add (offset p (List.length (encodings xs))) (W 731)),bits).
Proof.
  revert d p. induction xs as [|[r code] xs IH]; intros d p Good Code Stack.
  - cbn [drive List.length reload encodings].
    rewrite (jump_step _ d p bits Code eq_refl). reflexivity.
  - apply Forall_cons_iff in Good as [Head Tail].
    cbn [encodings] in Code. cbn [stackImage] in Stack.
    destruct (bytes_split _ _ _ _ Code) as [First More].
    destruct (bytes_split _ _ _ _ Stack) as [Word Rest].
    pose proof (pop_value rs d r p code bits Head First Word) as One.
    assert (Next : BytesAt (dmem (popped rs d r)) (regs (popped rs d r) RSP)
        (stackImage rs xs)).
    { rewrite (pop_stack rs d r (proj1 Head)). exact Rest. }
    pose proof (IH (popped rs d r) _ Tail More Next) as Later.
    rewrite offset_add in Later.
    cbn [List.length reload encodings]. rewrite List.app_length.
    cbn [drive] in Later |- *. rewrite One. exact Later.
Qed.

Lemma reloaded rs d :
  Nonvolatile rs (reload rs d pops) /\
  regs (reload rs d pops) RSP = offset (regs d RSP) 48 /\
  regs (reload rs d pops) RDI = regs d RDI /\
  regs (reload rs d pops) RSI = regs d RSI /\
  dmem (reload rs d pops) = dmem d.
Proof.
  split; [unfold Nonvolatile; repeat split; reflexivity|]. split.
  - change (offset (offset (offset (offset (offset (offset (regs d RSP) 8) 8) 8) 8) 8) 8 =
      offset (regs d RSP) 48).
    rewrite !offset_add. reflexivity.
  - repeat split; reflexivity.
Qed.

Local Transparent offset.
Theorem restore_tail bias sp d bits rs :
  BytesAt (dmem d) (returnPC bias) continuation ->
  regs d RSP = address (sp+8) ->
  BytesAt (dmem d) (address (sp+336)) (savedWords rs) ->
  exists next,
    drive numericExecute 10 (State d (returnPC bias)) bits =
      Some (State next (printPC bias),bits) /\
    Nonvolatile rs next /\ regs next RSP = address (sp+384) /\
    regs next RDI = regs d RAX /\ regs next RSI = regs d RDX /\
    dmem next = dmem d.
Proof.
  intros Code Stack Words. unfold continuation in Code.
  destruct (bytes_split _ _ _ _ Code) as [Moves Rest].
  destruct (bytes_split _ _ _ _ Rest) as [Adjust Tail].
  pose proof (moved d _ bits Moves) as Begin.
  pose proof (adjust_step (args d) _ bits Adjust) as Change.
  set (start := adjusted (args d)).
  assert (SP : regs start RSP = address (sp+336)) by exact (adjust_stack (args d) sp Stack).
  assert (Slots : BytesAt (dmem start) (regs start RSP) (stackImage rs pops)).
  { rewrite SP. exact Words. }
  pose proof (run_pops pops rs start
    (offset (offset (returnPC bias) (List.length moves)) (List.length adjust))
    bits decoded Tail Slots) as EndRun.
  rewrite !offset_add in EndRun.
  assert (Dest : add (offset (returnPC bias) 28) (W 731) = printPC bias).
  { unfold offset,returnPC,printPC. rewrite U_W,W_add_mod,W_add_W.
    apply (f_equal W). change (1499049 + bias + 28 + 731 = 1499808 + bias). lia. }
  change (drive numericExecute 7 (State start (offset (returnPC bias) 13)) bits =
    Some (State (reload rs start pops) (add (offset (returnPC bias) 28) (W 731)),bits)) in EndRun.
  rewrite Dest in EndRun.
  exists (reload rs start pops). split.
  - refine (drive_more numericExecute 2 8 _ _ _ _ _ _ Begin _).
    change (choose (numericExecute (State (args d) (offset (returnPC bias) 6))) bits =
      Some (State start (offset (offset (returnPC bias) 6) 7),bits)) in Change.
    rewrite offset_add in Change.
    cbn [drive] in EndRun |- *. rewrite Change. exact EndRun.
  - destruct (reloaded rs start) as (Saved & PopSP & Arg & Status & Mem).
    split; [exact Saved|]. split.
    + rewrite PopSP,SP,address_offset. apply (f_equal address). lia.
    + exact (conj Arg (conj Status Mem)).
Qed.

End X64MainCalleeSaves.
Print Assumptions X64MainCalleeSaves.restore_tail.
