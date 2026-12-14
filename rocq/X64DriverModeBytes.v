(** ca_start_a0, checker.s lines 15-21. The 38 bytes at file 0x16d562
    (PIE virtual 0x16e562) have SHA256
    d026266cf9645091923d7447ce2234a732c358f1c6a34ddeff8837d812e1f426
    in the same ELF as X64DeclineBytes. Both rel32 destinations are
    ca_setup at virtual 0x1990ea. Extraction and the mapping to hardware
    remain external. Execution here ends before the first ca_setup fetch. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool
  Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Abi X64DeclineBytes X64DeclineUnified X64DriverEntryBytes.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Abi X64DeclineBytes X64DeclineUnified X64DriverEntryBytes.
Open Scope string_scope.
Open Scope Z_scope.
Set Implicit Arguments.
Module X64DriverModeBytes.

Definition modeBytes : list Z := [
  72; 184; 0; 0; 0; 0; 176; 5; 0; 0;
  73; 57; 193; 15; 130; 117; 171; 2; 0;
  72; 199; 192; 3; 0; 0; 0;
  73; 137; 128; 224; 167; 0; 0;
  233; 98; 171; 2; 0].
Definition ModeFits b := 0 <= b /\ b + 1675498 < wordModulus.
Definition setupPC b := W (b + 1675498).

(** Rebase memoryBytes by the distance between the two ELF symbols. *)
Definition modePC b i := imagePC (b - 174548) i.
Lemma mode_address b i : modePC b i = W (b + 1500514 + Z.of_nat i).
Proof. unfold modePC, imagePC, startVirtual. f_equal. lia. Qed.
Lemma first_address b : modePC b 0 = phaseA b.
Proof. rewrite mode_address. unfold phaseA. f_equal. lia. Qed.
Lemma mode_unsigned b i : ModeFits b -> (i < 38)%nat ->
  U (modePC b i) = b + 1500514 + Z.of_nat i.
Proof. intros [Lo Hi] I. rewrite mode_address, U_W, Z.mod_small by lia. reflexivity. Qed.

Definition ModeImage b (m : memory) : Prop :=
  forall i, (i < 38)%nat -> m (modePC b i) = Some (B (nth i modeBytes 0)).
Definition modeApart b a :=
  forall i j, (i < 38)%nat -> (j < 8)%nat -> modePC b i <> offset a j.
Lemma keep_mode b m a v :
  ModeImage b m -> modeApart b a -> ModeImage b (store 8 m a (U v)).
Proof.
  intros Loaded Apart i I. rewrite store_word_frame.
  - apply Loaded; exact I.
  - intros j J. apply Apart; assumption.
Qed.

Fixpoint modeWindow (i n : nat) : list Z :=
  match n with
  | O => []
  | Datatypes.S k => nth i modeBytes 0 :: modeWindow (Datatypes.S i) k
  end.
Definition modeWidth (i : nat) := Nat.min 10 (38 - i).

Lemma mode_nth i : (i < 38)%nat -> 0 <= nth i modeBytes 0 < 256.
Proof.
  intro I. assert (Valid : forallb byteValid modeBytes = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Valid.
  assert (Member : In (nth i modeBytes 0) modeBytes).
  { apply nth_In. exact I. }
  specialize (Valid _ Member). unfold byteValid in Valid.
  apply andb_true_iff in Valid. destruct Valid as [Lo Hi].
  apply Z.leb_le in Lo. apply Z.ltb_lt in Hi. lia.
Qed.
Lemma mode_loaded b m i n : ModeImage b m -> (i + n <= 38)%nat ->
  memoryBytes (b - 174548) m i n = Some (modeWindow i n).
Proof.
  revert i. induction n as [|n IH]; intros i Loaded Bound; [reflexivity|].
  cbn [memoryBytes modeWindow].
  pose proof (Loaded i ltac:(lia)) as First. unfold modePC in First.
  rewrite First, (IH (Datatypes.S i) Loaded ltac:(lia)).
  rewrite UB_B, Z.mod_small by (apply mode_nth; lia). reflexivity.
Qed.

(** Only lower a relative transfer after checking its destination. *)
Definition toSetup b (next : nat) delta (op : instruction) :=
  let target := W (b + 1500514 + Z.of_nat next + delta) in
  if eqb target (setupPC b) then Some (op, modePC b next) else None.

Definition decodeMode b (i : nat) (xs : list Z) : option (instruction * word) :=
  match decodeSmall xs with
  | Some (Plain op width) => Some (op, modePC b (i + width))
  | Some (RelativeBelow _ _) => None
  | None =>
    match xs with
    | 15 :: 130 :: disp =>
      match readImmediate 4 disp with
      | Some z => toSetup b (i + 6) (signExtend32 z) (JumpIf CB "ca_setup")
      | None => None
      end
    | 73 :: 137 :: 128 :: disp =>
      match readImmediate 4 disp with
      | Some z => Some (Mov64 (Mem (Addr R8 None (signExtend32 z))) (RM (Reg RAX)),
                        modePC b (i + 7))
      | None => None
      end
    | 233 :: disp =>
      match readImmediate 4 disp with
      | Some z => toSetup b (i + 5) (signExtend32 z) (Jump "ca_setup")
      | None => None
      end
    | _ => None
    end
  end.

Definition modeFetch b (m : memory) (position : word) :=
  let delta := U position - (b + 1500514) in
  if (0 <=? delta) && (delta <? 38) then
    let i := Z.to_nat delta in
    match memoryBytes (b - 174548) m i (modeWidth i) with
    | Some xs => decodeMode b i xs
    | None => None
    end
  else None.

Lemma mode_fetch_window b m i : ModeFits b -> ModeImage b m -> (i < 38)%nat ->
  modeFetch b m (modePC b i) = decodeMode b i (modeWindow i (modeWidth i)).
Proof.
  intros Fits Loaded I. unfold modeFetch.
  rewrite mode_unsigned by assumption.
  replace (b + 1500514 + Z.of_nat i - (b + 1500514)) with (Z.of_nat i) by lia.
  rewrite Nat2Z.id.
  assert (Lo : (0 <=? Z.of_nat i) = true) by (apply Z.leb_le; lia).
  assert (Hi : (Z.of_nat i <? 38) = true) by (apply Z.ltb_lt; lia).
  rewrite Lo, Hi. cbn [andb].
  rewrite mode_loaded; [reflexivity|exact Loaded|].
  unfold modeWidth. pose proof (Nat.le_min_r 10 (38-i)). lia.
Qed.

Lemma mode_branch b m : ModeFits b -> ModeImage b m ->
  modeFetch b m (modePC b 13) = Some (JumpIf CB "ca_setup", modePC b 19).
Proof.
  intros Fits Loaded. rewrite mode_fetch_window by (try assumption; lia).
  change (toSetup b 19 174965 (JumpIf CB "ca_setup") =
    Some (JumpIf CB "ca_setup", modePC b 19)).
  unfold toSetup, setupPC.
  replace (b + 1500514 + Z.of_nat 19 + 174965) with (b + 1675498) by lia.
  now rewrite eqb_refl.
Qed.
Lemma mode_jump b m : ModeFits b -> ModeImage b m ->
  modeFetch b m (modePC b 33) = Some (Jump "ca_setup", modePC b 38).
Proof.
  intros Fits Loaded. rewrite mode_fetch_window by (try assumption; lia).
  change (toSetup b 38 174946 (Jump "ca_setup") = Some (Jump "ca_setup", modePC b 38)).
  unfold toSetup, setupPC.
  replace (b + 1500514 + Z.of_nat 38 + 174946) with (b + 1675498) by lia.
  now rewrite eqb_refl.
Qed.

(** A single dynamic execution over both disjoint code segments. Every
    successful driver fetch keeps the exact old instruction and labels. *)
Definition modeLabels b label :=
  if String.eqb label "ca_setup" then setupPC b else driverLabels b label.
Definition driverAndMode b s :=
  let m := dmem (machine s) in
  match entryFetch b m (pc s) with
  | Some _ => execute (Executable (driverLabels b) (entryFetch b m)) s
  | None => execute (Executable (modeLabels b) (modeFetch b m)) s
  end.
Fixpoint run b (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k => All (run b k Q) (driverAndMode b s)
  end.

Lemma continue_driver b n k (P Q : state -> Prop) s :
  steps b n P s -> (forall t, P t -> run b k Q t) -> run b (n + k) Q s.
Proof.
  revert s. induction n as [|n IH]; intros s First Next.
  - apply Next. exact First.
  - change (All (steps b n P)
      (execute (Executable (driverLabels b) (entryFetch b (dmem (machine s)))) s)) in First.
    change (All (run b (n + k) Q) (driverAndMode b s)).
    unfold driverAndMode. cbn zeta.
    destruct (entryFetch b (dmem (machine s)) (pc s)) eqn:Fetch.
    + eapply All_mono; [|exact First]. intros t Prefix. apply IH; assumption.
    + unfold execute in First. cbn [fetch] in First.
      rewrite Fetch in First. exact (False_rect _ First).
Qed.

Lemma mode_step b n Q d i op next : ModeFits b -> (i < 38)%nat ->
  modeFetch b (dmem d) (modePC b i) = Some (op, next) ->
  All (run b n Q) (interp (modeLabels b) next op d
    (fun t => Done (State t next)) (fun a t => Done (State t a))) ->
  run b (Datatypes.S n) Q (State d (modePC b i)).
Proof.
  intros Fits I Fetch Next.
  assert (Miss : entryFetch b (dmem d) (modePC b i) = None).
  { unfold entryFetch. rewrite mode_unsigned by assumption.
    assert (Negative : (0 <=? b + 1500514 + Z.of_nat i - (b + startVirtual)) = false).
    { apply Z.leb_gt. unfold startVirtual. lia. }
    rewrite Negative. reflexivity. }
  cbn [run]. unfold driverAndMode. cbn [machine pc]. rewrite Miss.
  unfold execute. cbn [fetch machine pc]. rewrite Fetch. exact Next.
Qed.

Definition modeCell d := W (U (regs d R8) + 42976).
Definition modeCompared d :=
  setFlags (setReg d RAX (W allocation))
    (subFlags (regs d R9) (W allocation) (sub (regs d R9) (W allocation))).
Definition modeWritten d :=
  setMem (setReg (modeCompared d) RAX (W 3)) (store 8 (dmem d) (modeCell d) (U (W 3))).

Lemma passes_mode_guard d : regs d R9 = W allocation ->
  test CB (status (modeCompared d)) = false.
Proof.
  intro Size. unfold modeCompared. cbn [setFlags status].
  now rewrite cmp_unsigned_below, Size, Z.ltb_irrefl.
Qed.
Lemma mode_address_store d : addr d (Addr R8 None 42976) = modeCell d.
Proof.
  change (W (U (regs d R8) + 42976 + 0) = W (U (regs d R8) + 42976)).
  now rewrite Z.add_0_r.
Qed.

Lemma execute_first_mode b d (Q : state -> Prop) :
  ModeFits b -> ModeImage b (dmem d) -> regs d R9 = W allocation ->
  (exists old, load 8 (dmem d) (modeCell d) = Some old) ->
  modeApart b (modeCell d) ->
  Q (State (modeWritten d) (setupPC b)) ->
  run b 6 Q (State d (phaseA b)).
Proof.
  intros Fits Loaded Size Owned Apart Next. rewrite <- first_address.
  eapply mode_step with (op := Mov64 (Reg RAX) (Imm allocation))
    (next := modePC b 10); [exact Fits|lia| |].
  { rewrite mode_fetch_window by (try assumption; lia). reflexivity. }
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply mode_step with (op := Cmp (Reg R9) (RM (Reg RAX)))
    (next := modePC b 13); [exact Fits|lia| |].
  { rewrite mode_fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64.
  change (run b 4 Q (State (modeCompared d) (modePC b 13))).
  eapply mode_step; [exact Fits|lia|apply mode_branch; [exact Fits|exact Loaded]|].
  cbn [interp]. rewrite passes_mode_guard by exact Size. cbn [All].
  eapply mode_step with (op := Mov64 (Reg RAX) (Imm 3))
    (next := modePC b 26); [exact Fits|lia| |].
  { rewrite mode_fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply mode_step with (op := Mov64 (Mem (Addr R8 None 42976)) (RM (Reg RAX)))
    (next := modePC b 33); [exact Fits|lia| |].
  { rewrite mode_fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM].
  apply writeMem_wp. rewrite mode_address_store. split; [exact Owned|].
  change (run b 1 Q (State (modeWritten d) (modePC b 33))).
  eapply mode_step; [exact Fits|lia|apply mode_jump; [exact Fits|]|exact Next].
  change (ModeImage b (store 8 (dmem d) (modeCell d) (U (W 3)))).
  apply keep_mode; assumption.
Qed.

(** The mode word precedes both scratch words at any R8, even when
    address arithmetic wraps. These two separations need no caller premise. *)
Lemma mode_before_saves d i j : (i < 8)%nat -> (j < 16)%nat ->
  offset (modeCell d) i <> offset (scratch d) j.
Proof.
  intros I J. unfold modeCell, scratch, offset, add.
  rewrite !U_W, !W_add_mod.
  change (W (U (regs d R8) + 42976 + Z.of_nat i) <>
          W (U (regs d R8) + 6253472382976 + Z.of_nat j)).
  intro Same. apply (f_equal U) in Same. rewrite !U_W in Same.
  pose proof (Z.div_mod (U (regs d R8) + 42976 + Z.of_nat i)
    wordModulus ltac:(unfold wordModulus; lia)) as Low.
  pose proof (Z.div_mod (U (regs d R8) + 6253472382976 + Z.of_nat j)
    wordModulus ltac:(unfold wordModulus; lia)) as High.
  unfold wordModulus in *. lia.
Qed.
Lemma mode_scratch d : DisjointWords (modeCell d) (scratch d).
Proof. intros i j I J. apply mode_before_saves; lia. Qed.
Lemma mode_second d : DisjointWords (modeCell d) (returnSlot d).
Proof.
  intros i j I J. unfold returnSlot. rewrite offset_add. apply mode_before_saves; lia.
Qed.

Record ModeFrame b d : Prop := {
  owns_mode : exists old, load 8 (dmem d) (modeCell d) = Some old;
  mode_stack : DisjointWords (modeCell d) (regs d RSP);
  mode_driver_code : codeApart b (modeCell d);
  mode_callee_code : modeApart b (modeCell d);
  scratch_callee_code : modeApart b (scratch d);
  second_callee_code : modeApart b (returnSlot d);
  stack_callee_code : modeApart b (regs d RSP)
}.

Definition SetupResult b d target (s : state) :=
  pc s = setupPC b /\
  regs (machine s) RAX = W 3 /\
  regs (machine s) R9 = W allocation /\
  regs (machine s) R11 = target /\
  regs (machine s) R15 = regs d R8 /\
  (forall r, r <> RAX -> r <> R11 -> r <> R15 -> r <> R9 ->
    regs (machine s) r = regs d r) /\
  zmms (machine s) = zmms d /\
  dmem (machine s) = store 8 (callMemory b d target) (modeCell d) (U (W 3)) /\
  load 8 (dmem (machine s)) (modeCell d) = Some 3 /\
  load 8 (dmem (machine s)) (scratch d) = Some (U (regs d R15)) /\
  load 8 (dmem (machine s)) (returnSlot d) = Some (U target) /\
  load 8 (dmem (machine s)) (regs d RSP) = Some (U (imagePC b 55)) /\
  CodeImage b (dmem (machine s)) /\ ModeImage b (dmem (machine s)).

Lemma first_call_to_setup b d target s :
  ModeFits b -> ModeImage b (dmem d) -> ModeFrame b d ->
  FirstCallResult b d target s -> run b 6 (SetupResult b d target) s.
Proof.
  intros Fits Loaded Frame Call. destruct s as [t a].
  unfold FirstCallResult in Call. cbn [machine pc] in Call.
  destruct Call as (At & SP & AX & V11 & V15 & V9 & Reg & Vectors & Mem &
    Saved & Return & Stack & Code). subst a.
  assert (Cell : modeCell t = modeCell d).
  { unfold modeCell. rewrite (Reg R8) by discriminate. reflexivity. }
  assert (Mode : ModeImage b (dmem t)).
  { rewrite Mem. unfold callMemory, entryMemory, saveMemory.
    apply keep_mode; [|exact (stack_callee_code Frame)].
    apply keep_mode; [|exact (second_callee_code Frame)].
    apply keep_mode; [exact Loaded|exact (scratch_callee_code Frame)]. }
  apply execute_first_mode; [exact Fits|exact Mode|exact V9| | |].
  { rewrite Cell, Mem. unfold callMemory, entryMemory, saveMemory.
    rewrite store_preserves_disjoint_word by (apply disjoint_words_sym; exact (mode_stack Frame)).
    rewrite store_preserves_disjoint_word by (apply disjoint_words_sym; apply mode_second).
    rewrite store_preserves_disjoint_word by (apply disjoint_words_sym; apply mode_scratch).
    exact (owns_mode Frame). }
  { rewrite Cell. exact (mode_callee_code Frame). }
  unfold SetupResult. cbn [pc machine modeWritten setMem dmem]. rewrite Cell.
  repeat split; try reflexivity.
  - exact V9.
  - exact V11.
  - exact V15.
  - intros r A B C D.
    cbn [modeWritten modeCompared regs setMem setReg setFlags].
    repeat rewrite putReg_other by exact A.
    apply Reg; assumption.
  - exact Vectors.
  - now rewrite Mem.
  - rewrite load_store_word. reflexivity.
  - rewrite store_preserves_disjoint_word by apply mode_scratch. exact Saved.
  - rewrite store_preserves_disjoint_word by apply mode_second. exact Return.
  - rewrite store_preserves_disjoint_word by exact (mode_stack Frame). exact Stack.
  - apply store_keeps_image; [exact Code|exact (mode_driver_code Frame)].
  - apply keep_mode; [exact Mode|exact (mode_callee_code Frame)].
Qed.

Theorem actual_driver_reaches_setup b d target :
  ModeFits b -> CodeImage b (dmem d) -> ModeImage b (dmem d) ->
  driverNeed <= U (regs d R9) -> EntryMemory b d target -> ModeFrame b d ->
  run b 17 (SetupResult b d target) (State d (imagePC b 0)).
Proof.
  intros Fits Code Mode Large Entry Frame.
  assert (DriverFits : ImageFits b).
  { destruct Fits as [Lo Hi]. unfold ImageFits, startVirtual. lia. }
  eapply continue_driver with (n := 11%nat) (k := 6%nat) (P := FirstCallResult b d target).
  - apply actual_driver_enters_first_call; assumption.
  - intros s Result. apply first_call_to_setup; assumption.
Qed.
Print Assumptions actual_driver_reaches_setup.
End X64DriverModeBytes.
