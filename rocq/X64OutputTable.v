(** The bounded MOVSXD reads the signed little-endian offset from the live ELF image. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes
  X64OutputCalls X64OutputDispatch X64OutputPaths
  X64MemoryOwnership X64ELFMapping X64OutputFrame X64OutputReason AguaLGenLea.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes
  X64OutputCalls X64OutputDispatch X64OutputPaths
  X64MemoryOwnership X64ELFMapping X64OutputFrame X64OutputReason AguaLGenLea.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64OutputTable.

Definition tableAddr := Addr RSI (Some (RCX,Sc4)) 0.
Definition tableEntry b i := site b (1454308 + 4*i).
Definition sumData d :=
  let a := regs d RSI in let v := regs d RDX in
  setReg (setFlags d (addFlags a v (add a v))) RDX (add a v).
Definition Message m b x ptr :=
  (639 < U x /\ ptr = site b 8473) \/
  (U x <= 639 /\ exists raw,
    load 4 m (tableEntry b (why x)) = Some raw /\
    ptr = site b (1454308 + sign32 raw)).

Lemma read_table f m b i :
  ImageAt f b m -> 0 <= i < 160 ->
  exists raw, load 4 m (tableEntry b i) = Some raw.
Proof.
  intros Image Range. apply load_owned. intros j J.
  unfold tableEntry. rewrite (advance b (1454308+4*i) j _ eq_refl).
  exists (X64ELFMapping.octet f (1454308+4*i+Z.of_nat j)).
  apply Image. unfold Offsets. lia.
Qed.

Lemma table_address b d :
  addr (setReg d RSI (site b 1454308)) tableAddr = tableEntry b (U (regs d RCX)).
Proof.
  change (W (U (site b 1454308)+0+4*U (regs d RCX)) = site b (1454308+4*U (regs d RCX))).
  unfold site. rewrite Z.add_0_r, U_W, W_add_mod. apply (f_equal W). lia.
Qed.

Lemma load_step b d bits raw :
  Loaded (dmem d) b -> load 4 (dmem d) (addr d tableAddr) = Some raw ->
  Step b 1499924 d bits 1499928 (setReg d RDX (W (sign32 raw))) bits.
Proof.
  intros Code Read.
  refine (extra_step b 1499924 1499928 d bits signOffset (SignLoad RDX tableAddr)
    4 _ _ _ eq_refl _ _ _ (at_signOffset _ _ Code)).
  - cbn [signOffset List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
  - pose proof (@load_range 4 _ _ _ Read) as Bound.
    change (0 <= raw < 4294967296) in Bound.
    cbn [runExtra]. unfold readMem. rewrite Read, U_W, Z.mod_small by (unfold wordModulus; lia).
    reflexivity.
Qed.

Lemma add_step b d bits :
  Loaded (dmem d) b -> Step b 1499928 d bits 1499931 (sumData d) bits.
Proof.
  intro Code. refine (regular_step b 1499928 1499931 d bits addTable
    (Bin Add (Reg RDX) (RM (Reg RSI))) 3 _ _ _ eq_refl _ _ (at_addTable _ _ Code)).
  - cbn [addTable List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readOp]. rewrite !readReg64, writeReg64. reflexivity.
Qed.

Lemma short_jump b d bits :
  Loaded (dmem d) b -> Step b 1499931 d bits 1499940 d bits.
Proof.
  intro Code. pose proof (at_jumpMessage _ _ Code) as Bytes.
  destruct (current_prefix 15 _ _ _ Bytes ltac:(cbn [jumpMessage List.length]; lia))
    as [suffix Window].
  set (p := site b 1499931).
  assert (Target : numericTarget p (jumpMessage ++ suffix) = add (offset p 2) (W 7))
    by reflexivity.
  assert (Decode : numericDecode p (jumpMessage ++ suffix) = Some (Jump EmptyString,2%nat)).
  { change ((if X64Words.eqb (add (offset p 2) (W 7)) (add (offset p 2) (W 7))
      then Some (Jump EmptyString,2%nat) else None) = Some (Jump EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl. }
  unfold Step. apply lift_step. unfold numericExecute. cbn [machine pc]. rewrite Window.
  fold p. rewrite Decode, Target. unfold p.
  rewrite (advance b 1499931 2 1499933 eq_refl), (X64OutputSteps.relocate b 1499933 7 1499940 eq_refl).
  reflexivity.
Qed.

Theorem message_run f b d bits x :
  Loaded (dmem d) b -> ImageAt f b (dmem d) -> U (regs d RCX) = why x ->
  exists steps out, (steps <= 4)%nat /\
    drive outputExecute steps
      (State d (site b (if 639 <? U x then 1499933 else 1499917))) bits =
      Some (State out (site b 1499940),bits) /\
    dmem out = dmem d /\ regs out RSP = regs d RSP /\ regs out RAX = regs d RAX /\
    regs out RCX = regs d RCX /\ Message (dmem d) b x (regs out RDX).
Proof.
  intros Code Image Reason. destruct (639 <? U x) eqn:Over.
  - apply Z.ltb_lt in Over. exists 1%nat,(setReg d RDX (site b 8473)).
    split; [lia|]. split.
    + exact (link b 1499933 1499940 d bits _ bits 0 _ _ (run_unknownPtr b d bits Code) eq_refl).
    + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. left. exact (conj Over eq_refl).
  - apply Z.ltb_ge in Over. assert (Inside : 0 <= why x < 160).
    { unfold why. pose proof (U_range x). split.
      - apply Z.div_pos; lia.
      - apply Z.div_lt_upper_bound; lia. }
    destruct (read_table f _ b _ Image Inside) as [raw Read].
    set (a := setReg d RSI (site b 1454308)).
    set (v := setReg a RDX (W (sign32 raw))).
    assert (Load : load 4 (dmem a) (addr a tableAddr) = Some raw).
    { unfold a. rewrite table_address, Reason. exact Read. }
    pose proof (run_reasonTable b d bits Code) as Table.
    pose proof (load_step b a bits raw Code Load) as ReadStep.
    pose proof (add_step b v bits Code) as Sum.
    pose proof (short_jump b (sumData v) bits Code) as Jump.
    exists 4%nat, (sumData v). split; [lia|]. split.
    + unfold Step in Table, ReadStep, Sum, Jump. cbn [drive].
      rewrite Table. fold a. rewrite ReadStep. fold v. rewrite Sum, Jump. reflexivity.
    + split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. right. split; [exact Over|]. exists raw. split; [exact Read|].
      exact (X64OutputSteps.relocate b 1454308 (sign32 raw) _ eq_refl).
Qed.

End X64OutputTable.
Print Assumptions X64OutputTable.message_run.
