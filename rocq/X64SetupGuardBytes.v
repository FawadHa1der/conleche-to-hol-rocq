(** ca_setup, checker.s lines 21892-21899 and Compiler/Abi.lean abiHead.
    The 39 bytes at file 0x1980ea (PIE virtual 0x1990ea) have SHA256
    48d4e580135e0ea35a635b131c933c700e5e7e73771a228f8cd9d692c2c7d374
    in the ELF pinned by X64DeclineBytes. All three near branches go to
    ca_abi_decline at virtual 0x1ae883. ELF extraction and the hardware
    interpretation of the scalar operations remain external.

    Fetch from the current data memory for all three code slices. On
    success the first instruction still supplied by Host is the first
    descriptor-store instruction at virtual 0x199111. On failure the byte
    execution here stops at the decline label before the first MOV. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool
  Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64MemoryOwnership X64Layout X64BranchHoare X64JumpHoare X64Abi
  X64DeclineBytes X64DeclineUnified X64DriverEntryBytes X64DriverModeBytes
  AguaLCompilerCmp AguaLAbiLayout AguaLAbiStub AguaLAbiHead AguaLAbiStores
  AguaLAbiStoreStep AguaLAbiStoreMemory AguaLAbiStoresExec AguaLAbiHeadOwned
  AguaLAbiTail AguaLAbiExecute.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64MemoryOwnership X64Layout X64BranchHoare X64JumpHoare X64Abi
  X64DeclineBytes X64DeclineUnified X64DriverEntryBytes X64DriverModeBytes
  AguaLCompilerCmp AguaLAbiLayout AguaLAbiStub AguaLAbiHead AguaLAbiStores
  AguaLAbiStoreStep AguaLAbiStoreMemory AguaLAbiStoresExec AguaLAbiHeadOwned
  AguaLAbiTail AguaLAbiExecute.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64SetupGuardBytes.
Local Opaque Nat.pow abiSlot abiNeed.

Definition guardBytes : list Z := [
  72; 184; 0; 0; 0; 0; 176; 5; 0; 0;
  73; 57; 193; 15; 130; 134; 87; 1; 0;
  72; 131; 254; 0; 15; 140; 124; 87; 1; 0;
  72; 131; 249; 0; 15; 140; 114; 87; 1; 0].
Definition GuardFits b := 0 <= b /\ b + 1763459 < wordModulus.
Definition declinePC b := W (b + 1763459).
Definition guardPC b i := imagePC (b + 436) i.
Lemma guard_address b i : guardPC b i = W (b + 1675498 + Z.of_nat i).
Proof. unfold guardPC, imagePC, startVirtual. f_equal. lia. Qed.
Lemma guard_start b : guardPC b 0 = setupPC b.
Proof. rewrite guard_address. unfold setupPC. f_equal. lia. Qed.
Lemma guard_unsigned b i : GuardFits b -> (i < 39)%nat ->
  U (guardPC b i) = b + 1675498 + Z.of_nat i.
Proof. intros [Lo Hi] I. rewrite guard_address, U_W, Z.mod_small by lia. reflexivity. Qed.

Definition GuardImage b (m : memory) : Prop :=
  forall i, (i < 39)%nat -> m (guardPC b i) = Some (B (nth i guardBytes 0)).
Definition guardApart b a :=
  forall i j, (i < 39)%nat -> (j < 8)%nat -> guardPC b i <> offset a j.
Lemma keep_guard b m a v :
  GuardImage b m -> guardApart b a -> GuardImage b (store 8 m a (U v)).
Proof.
  intros Loaded Apart i I. rewrite store_word_frame.
  - apply Loaded; exact I.
  - intros j J. apply Apart; assumption.
Qed.

Fixpoint guardWindow (i n : nat) : list Z :=
  match n with
  | O => []
  | Datatypes.S k => nth i guardBytes 0 :: guardWindow (Datatypes.S i) k
  end.
Definition guardWidth (i : nat) := Nat.min 10 (39 - i).
Lemma guard_nth i : (i < 39)%nat -> 0 <= nth i guardBytes 0 < 256.
Proof.
  intro I. assert (Valid : forallb byteValid guardBytes = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Valid.
  assert (Member : In (nth i guardBytes 0) guardBytes).
  { apply nth_In. exact I. }
  specialize (Valid _ Member). unfold byteValid in Valid.
  apply andb_true_iff in Valid. destruct Valid as [Lo Hi].
  apply Z.leb_le in Lo. apply Z.ltb_lt in Hi. lia.
Qed.
Lemma guard_loaded b m i n : GuardImage b m -> (i + n <= 39)%nat ->
  memoryBytes (b + 436) m i n = Some (guardWindow i n).
Proof.
  revert i. induction n as [|n IH]; intros i Loaded Bound; [reflexivity|].
  cbn [memoryBytes guardWindow].
  pose proof (Loaded i ltac:(lia)) as First. unfold guardPC in First.
  rewrite First, (IH (Datatypes.S i) Loaded ltac:(lia)).
  rewrite UB_B, Z.mod_small by (apply guard_nth; lia). reflexivity.
Qed.

(** Lower a near JB or JL only after checking the signed displacement. *)
Definition guardBranch b (next : nat) delta cc :=
  let target := W (b + 1675498 + Z.of_nat next + delta) in
  if eqb target (declinePC b)
  then Some (JumpIf cc abiDeclineLabel, guardPC b next)
  else None.

Definition decodeGuard b (i : nat) (xs : list Z) : option (instruction * word) :=
  match decodeSmall xs with
  | Some (Plain op width) => Some (op, guardPC b (i + width))
  | Some (RelativeBelow _ _) => None
  | None =>
    match xs with
    | 15 :: op :: disp =>
      match readImmediate 4 disp with
      | Some z =>
        if op =? 130 then guardBranch b (i + 6) (signExtend32 z) CB
        else if op =? 140 then guardBranch b (i + 6) (signExtend32 z) CL
        else None
      | None => None
      end
    | 72 :: 131 :: modrm :: imm :: _ =>
      if byteValid imm then
        let cmp r := Some (Cmp (Reg r) (Imm (signExtend8 imm)), guardPC b (i + 4)) in
        if modrm =? 254 then cmp RSI else if modrm =? 249 then cmp RCX else None
      else None
    | _ => None
    end
  end.

Definition guardFetch b (m : memory) (position : word) :=
  let delta := U position - (b + 1675498) in
  if (0 <=? delta) && (delta <? 39) then
    let i := Z.to_nat delta in
    match memoryBytes (b + 436) m i (guardWidth i) with
    | Some xs => decodeGuard b i xs
    | None => None
    end
  else None.
Lemma guard_fetch_window b m i : GuardFits b -> GuardImage b m -> (i < 39)%nat ->
  guardFetch b m (guardPC b i) = decodeGuard b i (guardWindow i (guardWidth i)).
Proof.
  intros Fits Loaded I. unfold guardFetch.
  rewrite guard_unsigned by assumption.
  replace (b + 1675498 + Z.of_nat i - (b + 1675498)) with (Z.of_nat i) by lia.
  rewrite Nat2Z.id.
  assert (Lo : (0 <=? Z.of_nat i) = true) by (apply Z.leb_le; lia).
  assert (Hi : (Z.of_nat i <? 39) = true) by (apply Z.ltb_lt; lia).
  rewrite Lo, Hi. cbn [andb].
  rewrite guard_loaded; [reflexivity|exact Loaded|].
  unfold guardWidth. pose proof (Nat.le_min_r 10 (39-i)). lia.
Qed.
Lemma guard_target b next delta cc :
  1675498 + Z.of_nat next + delta = 1763459 ->
  guardBranch b next delta cc = Some (JumpIf cc abiDeclineLabel, guardPC b next).
Proof.
  intro Target. unfold guardBranch, declinePC.
  replace (b + 1675498 + Z.of_nat next + delta) with (b + 1763459) by lia.
  now rewrite eqb_refl.
Qed.
Lemma guard_size_jump b m : GuardFits b -> GuardImage b m ->
  guardFetch b m (guardPC b 13) = Some (JumpIf CB abiDeclineLabel, guardPC b 19).
Proof.
  intros Fits Loaded. rewrite guard_fetch_window by (try assumption; lia).
  exact (guard_target b 19 87942 CB eq_refl).
Qed.
Lemma guard_input_jump b m : GuardFits b -> GuardImage b m ->
  guardFetch b m (guardPC b 23) = Some (JumpIf CL abiDeclineLabel, guardPC b 29).
Proof.
  intros Fits Loaded. rewrite guard_fetch_window by (try assumption; lia).
  exact (guard_target b 29 87932 CL eq_refl).
Qed.
Lemma guard_pins_jump b m : GuardFits b -> GuardImage b m ->
  guardFetch b m (guardPC b 33) = Some (JumpIf CL abiDeclineLabel, guardPC b 39).
Proof.
  intros Fits Loaded. rewrite guard_fetch_window by (try assumption; lia).
  exact (guard_target b 39 87922 CL eq_refl).
Qed.

Definition guardLabels b name :=
  if String.eqb name abiDeclineLabel then declinePC b else modeLabels b name.
Definition guardExecute b s :=
  let m := dmem (machine s) in
  match entryFetch b m (pc s), modeFetch b m (pc s) with
  | None, None => execute (Executable (guardLabels b) (guardFetch b m)) s
  | _, _ => driverAndMode b s
  end.
Fixpoint guardRun b (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k => All (guardRun b k Q) (guardExecute b s)
  end.

Lemma continue_prefix b n k (P Q : state -> Prop) s :
  run b n P s -> (forall t, P t -> guardRun b k Q t) -> guardRun b (n + k) Q s.
Proof.
  revert s. induction n as [|n IH]; intros s First Next.
  - apply Next. exact First.
  - change (All (run b n P) (driverAndMode b s)) in First.
    change (All (guardRun b (n + k) Q) (guardExecute b s)).
    assert (Same : guardExecute b s = driverAndMode b s).
    { unfold guardExecute. cbn zeta.
      destruct (entryFetch b (dmem (machine s)) (pc s)) eqn:Entry; [reflexivity|].
      destruct (modeFetch b (dmem (machine s)) (pc s)) eqn:Mode; [reflexivity|].
      unfold driverAndMode in First. cbn zeta in First. rewrite Entry in First.
      unfold execute in First. cbn [fetch] in First. rewrite Mode in First.
      exact (False_rect _ First). }
    rewrite Same. eapply All_mono; [|exact First]. intros t Prefix. apply IH; assumption.
Qed.
Lemma guard_step b n Q d i op next : GuardFits b -> (i < 39)%nat ->
  guardFetch b (dmem d) (guardPC b i) = Some (op, next) ->
  All (guardRun b n Q) (interp (guardLabels b) next op d
    (fun t => Done (State t next)) (fun a t => Done (State t a))) ->
  guardRun b (Datatypes.S n) Q (State d (guardPC b i)).
Proof.
  intros Fits I Fetch Next.
  assert (Entry : entryFetch b (dmem d) (guardPC b i) = None).
  { unfold entryFetch. rewrite guard_unsigned by assumption.
    assert (Past : (b + 1675498 + Z.of_nat i - (b + startVirtual) <? 140) = false).
    { apply Z.ltb_ge. unfold startVirtual. lia. }
    rewrite Past, andb_false_r. reflexivity. }
  assert (Mode : modeFetch b (dmem d) (guardPC b i) = None).
  { unfold modeFetch. rewrite guard_unsigned by assumption.
    assert (Past : (b + 1675498 + Z.of_nat i - (b + 1500514) <? 38) = false).
    { apply Z.ltb_ge. lia. }
    rewrite Past, andb_false_r. reflexivity. }
  cbn [guardRun]. unfold guardExecute. cbn [machine pc]. rewrite Entry, Mode.
  unfold execute. cbn [fetch machine pc]. rewrite Fetch. exact Next.
Qed.

Definition afterInputCount d := if S (regs d RSI) <? 0 then O else 2%nat.
Definition afterSizeCount d :=
  if U (regs d R9) <? U (W allocation) then O else (2 + afterInputCount d)%nat.
Definition guardCount d := (3 + afterSizeCount d)%nat.
Definition guardResult b d :=
  if U (regs d R9) <? U (W allocation) then State (headSizedW (W allocation) d) (declinePC b)
  else if S (regs d RSI) <? 0 then State (headInputW (W allocation) d) (declinePC b)
  else State (headStateW (W allocation) d)
    (if S (regs d RCX) <? 0 then declinePC b else guardPC b 39).

Lemma guard_size_test d :
  test CB (status (headSizedW (W allocation) d)) = (U (regs d R9) <? U (W allocation)).
Proof. exact (cmp_unsigned_below (regs d R9) (W allocation)). Qed.
Lemma guard_input_test d :
  test CL (status (headInputW (W allocation) d)) = (S (regs d RSI) <? 0).
Proof. exact (cmp_signed_less (regs d RSI) (W 0)). Qed.
Lemma guard_pins_test d :
  test CL (status (headStateW (W allocation) d)) = (S (regs d RCX) <? 0).
Proof. exact (cmp_signed_less (regs d RCX) (W 0)). Qed.

(** No resource-fit premise. Failure exits at step 3, 5 or 7, with the
    flags from the comparison that failed and no subsequent fetch. *)
Theorem actual_setup_guard_cases b d (Q : state -> Prop) :
  GuardFits b -> GuardImage b (dmem d) -> Q (guardResult b d) ->
  guardRun b (guardCount d) Q (State d (setupPC b)).
Proof.
  intros Fits Loaded Next. rewrite <- guard_start.
  change (guardRun b (3 + afterSizeCount d) Q (State d (guardPC b 0))).
  eapply guard_step with (op := Mov64 (Reg RAX) (Imm allocation))
    (next := guardPC b 10); [exact Fits|lia| |].
  { rewrite guard_fetch_window by (try assumption; lia). reflexivity. }
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply guard_step with (op := Cmp (Reg R9) (RM (Reg RAX)))
    (next := guardPC b 13); [exact Fits|lia| |].
  { rewrite guard_fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64.
  change (guardRun b (Datatypes.S (afterSizeCount d)) Q
    (State (headSizedW (W allocation) d) (guardPC b 13))).
  eapply guard_step; [exact Fits|lia|apply guard_size_jump; [exact Fits|exact Loaded]|].
  cbn [interp]. rewrite guard_size_test. unfold guardResult in Next. unfold afterSizeCount.
  destruct (U (regs d R9) <? U (W allocation)); [exact Next|]. cbn [All].
  eapply guard_step with (op := Cmp (Reg RSI) (Imm 0))
    (next := guardPC b 23); [exact Fits|lia| |].
  { rewrite guard_fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp]. rewrite readReg64. cbn [readOp].
  change (guardRun b (Datatypes.S (afterInputCount d)) Q
    (State (headInputW (W allocation) d) (guardPC b 23))).
  eapply guard_step; [exact Fits|lia|apply guard_input_jump; [exact Fits|exact Loaded]|].
  cbn [interp]. rewrite guard_input_test. unfold afterInputCount.
  destruct (S (regs d RSI) <? 0); [exact Next|]. cbn [All].
  eapply guard_step with (op := Cmp (Reg RCX) (Imm 0))
    (next := guardPC b 33); [exact Fits|lia| |].
  { rewrite guard_fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp]. rewrite readReg64. cbn [readOp].
  change (guardRun b 1 Q (State (headStateW (W allocation) d) (guardPC b 33))).
  eapply guard_step; [exact Fits|lia|apply guard_pins_jump; [exact Fits|exact Loaded]|].
  cbn [interp]. rewrite guard_pins_test. destruct (S (regs d RCX) <? 0); exact Next.
Qed.

Lemma actual_setup_guard_pass b d (Q : state -> Prop) :
  GuardFits b -> GuardImage b (dmem d) -> HeadFitsW (W allocation) d ->
  Q (State (headStateW (W allocation) d) (guardPC b 39)) ->
  guardRun b 7 Q (State d (setupPC b)).
Proof.
  intros Fits Loaded [Size [Input Pins]] Next.
  apply Z.ltb_ge in Size. apply Z.ltb_ge in Input. apply Z.ltb_ge in Pins.
  assert (Length : guardCount d = 7%nat).
  { unfold guardCount, afterSizeCount, afterInputCount. rewrite Size, Input. reflexivity. }
  rewrite <- Length. apply actual_setup_guard_cases; [exact Fits|exact Loaded|].
  unfold guardResult. rewrite Size, Input, Pins. exact Next.
Qed.

Definition GuardSafe b d :=
  forall a, a = scratch d \/ a = returnSlot d \/ a = regs d RSP \/ a = modeCell d ->
    guardApart b a.

Theorem actual_driver_to_stores b d target (Q : state -> Prop) :
  GuardFits b -> CodeImage b (dmem d) -> ModeImage b (dmem d) ->
  GuardImage b (dmem d) -> GuardSafe b d ->
  driverNeed <= U (regs d R9) -> EntryMemory b d target -> ModeFrame b d ->
  0 <= S (regs d RSI) -> 0 <= S (regs d RCX) ->
  (forall u, SetupResult b d target (State u (setupPC b)) ->
    Q (State (headStateW (W allocation) u) (guardPC b 39))) ->
  guardRun b 24 Q (State d (imagePC b 0)).
Proof.
  intros Fits Code Mode Loaded Safe Large Entry Frame Input Pins Next.
  assert (PrefixFits : ModeFits b).
  { destruct Fits as [Lo Hi]. unfold ModeFits. lia. }
  eapply continue_prefix with (n := 17%nat) (k := 7%nat) (P := SetupResult b d target).
  - apply actual_driver_reaches_setup; assumption.
  - intros [u a] Result. pose proof Result as Fields.
    unfold SetupResult in Fields. cbn [machine pc] in Fields.
    destruct Fields as (At & _ & Size & _ & _ & Other & _ & Bytes & _). subst a.
    apply actual_setup_guard_pass; [exact Fits| | |apply Next; exact Result].
    + rewrite Bytes. unfold callMemory, entryMemory, saveMemory.
      apply keep_guard; [|apply Safe; right; right; right; reflexivity].
      apply keep_guard; [|apply Safe; right; right; left; reflexivity].
      apply keep_guard; [|apply Safe; right; left; reflexivity].
      apply keep_guard; [exact Loaded|apply Safe; left; reflexivity].
    + unfold HeadFitsW. rewrite Size, (Other RSI), (Other RCX) by discriminate.
      split; [apply Z.le_refl|split; assumption].
Qed.

(** Prove the residual ABI contract from stores and tail only. Its
    pre-state is exactly the one computed by the decoded guard block. *)
Lemma stores_and_tail t d : SetupOwned 0 (abiVals t) d ->
  BranchTriple (storesCode 0 (abiVals t) ++ abiTail) "ca_enter" true
    (fun u => u = headState t d) (SetupExecuted t d).
Proof.
  intro Own. rewrite abi_tail_parts, !app_assoc. apply branch_taken_suffix.
  eapply triple_branch_bind.
  - apply abi_stores_correct. apply setup_owned_head, Own.
  - intros initialized Stores.
    eapply branch_weaken; [intros u Eq; exact Eq| |apply setup_enter_correct].
    intros ready ->.
    destruct (setup_enter_fields initialized) as [Table [Fuel [Memory [Vectors Registers]]]].
    destruct (abi_head_fields t d) as [HeadMemory [HeadVectors [_ HeadRegisters]]].
    constructor.
    + rewrite Table, (setup_stores_regs Stores) by discriminate. apply HeadRegisters; discriminate.
    + exact Fuel.
    + intros r A D I. rewrite Registers by assumption.
      rewrite (setup_stores_regs Stores) by assumption. apply HeadRegisters, A.
    + rewrite Vectors, (setup_stores_zmms Stores). exact HeadVectors.
    + rewrite Memory, (setup_stores_memory Stores). apply initialized_head_same.
Qed.

Lemma setup_result_owned b d target u t :
  SetupResult b d target (State u (setupPC b)) ->
  SetupOwned 0 (abiVals t) d -> SetupOwned 0 (abiVals t) u.
Proof.
  intros Result Own i I. unfold SetupResult in Result. cbn [machine] in Result.
  destruct Result as (_ & _ & _ & _ & _ & Other & _ & Bytes & _).
  unfold setupAddress. rewrite (Other R8) by discriminate. rewrite Bytes.
  unfold callMemory, entryMemory, saveMemory.
  eapply ownership_load; [apply store_ownership|].
  eapply ownership_load; [apply store_ownership|].
  eapply ownership_load; [apply store_ownership|].
  eapply ownership_load; [apply store_ownership|exact (Own i I)].
Qed.

Theorem actual_driver_setup_stores b d target t :
  GuardFits b -> CodeImage b (dmem d) -> ModeImage b (dmem d) ->
  GuardImage b (dmem d) -> GuardSafe b d ->
  driverNeed <= U (regs d R9) -> EntryMemory b d target -> ModeFrame b d ->
  0 <= S (regs d RSI) -> 0 <= S (regs d RCX) ->
  Z.of_nat (abiNeed t) = allocation -> SetupOwned 0 (abiVals t) d ->
  guardRun b 24
    (fun s => exists u, SetupResult b d target (State u (setupPC b)) /\
      s = State (headState t u) (guardPC b 39) /\
      forall program (h : Host program) site,
        Segment program site (storesCode 0 (abiVals t) ++ abiTail) ->
        addrOf h site = guardPC b 39 ->
        Eventually (hostExecutable h)
          (fun final => pc final = labels (hostExecutable h) "ca_enter" /\
            SetupExecuted t u (machine final)) s)
    (State d (imagePC b 0)).
Proof.
  intros Fits Code Mode Loaded Safe Large Entry Frame Input Pins Amount Owned.
  eapply actual_driver_to_stores with (target := target); try assumption.
  intros u Result. exists u. split; [exact Result|].
  assert (Head : headStateW (W allocation) u = headState t u).
  { unfold headState. now rewrite Amount. }
  rewrite Head. split; [reflexivity|].
  intros program h site SegmentAt Link. rewrite <- Link.
  pose proof (setup_result_owned b d target u t Result Owned) as Own.
  eapply (@stores_and_tail t u Own program h site (headState t u) _);
    [exact SegmentAt|reflexivity|].
  intros ready Executed. apply Ev_done. split; [reflexivity|exact Executed].
Qed.
Print Assumptions actual_setup_guard_cases.
Print Assumptions actual_driver_to_stores.
Print Assumptions actual_driver_setup_stores.
End X64SetupGuardBytes.
