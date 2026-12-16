(** Load the pinned loop constants from the relocated image, skip the
    untaken zero-count path and enter the first range test. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64NumericDecode
  X64NumericExecution X64ExecutionBound X64MainMoves X64ELFMapping X64OutputExecution
  X64OutputSteps X64OutputFrame X64PrintGuard X64OutputDispatch X64CallerSelect
  X64MainCalleeSaves AguaLELFCallerStack AguaLGenLea X64MainAdvance X64MainLoop.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64NumericDecode
  X64NumericExecution X64ExecutionBound X64MainMoves X64ELFMapping X64OutputExecution
  X64OutputSteps X64OutputFrame X64PrintGuard X64OutputDispatch X64CallerSelect
  X64MainAdvance X64MainLoop.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainLoopEntry.

Definition leaCount := [B 72; B 141; B 5; B 95; B 235; B 255; B 255].
Definition loadCount := [B 72; B 139; B 40].
Definition testCount := [B 72; B 133; B 237].
Definition skipSlots := [B 116; B 104].
Definition leaOffset := [B 72; B 141; B 5; B 56; B 235; B 255; B 255].
Definition loadOffset := [B 72; B 139; B 0].
Definition leaStride := [B 72; B 141; B 13; B 38; B 235; B 255; B 255].
Definition loadStride := [B 76; B 139; B 33].
Definition combineHigh := [B 78; B 141; B 44; B 32].
Definition readRegion := [B 72; B 139; B 12; B 36].
Definition addRegion := [B 73; B 1; B 205].
Definition combineLow := [B 72; B 141; B 28; B 8].
Definition padLow := [B 72; B 129; B 195; B 255; B 255; B 63; B 0].
Definition enterHint := [B 235; B 16].
Definition entryText := leaCount ++ loadCount ++ testCount ++ skipSlots ++ leaOffset ++
  loadOffset ++ leaStride ++ loadStride ++ combineHigh ++ readRegion ++ addRegion ++
  combineLow ++ padLow ++ enterHint.
Definition EntryAt m b := BytesAt m (site b 1498752) entryText.
Definition EntryFile f :=
  FileAt f 1494656 entryText /\
  FileAt f 1493478 (AguaLELFCallerStack.savedWord (W 180)) /\
  FileAt f 1493454 (AguaLELFCallerStack.savedWord (W 68719476736)) /\
  FileAt f 1493446 (AguaLELFCallerStack.savedWord (W 34359738368)).

Lemma entry_size : Z.of_nat (List.length entryText) = 59.
Proof. reflexivity. Qed.

Lemma loaded_constant f b m a v :
  ImageAt f b m -> 1454308 <= a -> a+8 <= 1493968 ->
  FileAt f a (AguaLELFCallerStack.savedWord v) ->
  load 8 m (site b a) = Some (U v).
Proof.
  intros Image Low High File. apply X64MainCalleeSaves.read_saved.
  refine (to_bytes f b m a a _ Image File _). intros i Bound.
  change (i < 8)%nat in Bound.
  unfold Offsets. lia.
Qed.

Lemma loaded_entry f b m :
  ImageAt f b m -> EntryFile f -> EntryAt m b /\
  load 8 m (site b 1493478) = Some (U (W 180)) /\
  load 8 m (site b 1493454) = Some (U (W 68719476736)) /\
  load 8 m (site b 1493446) = Some (U (W 34359738368)).
Proof.
  intros Image (Code & Count & First & Stride). split.
  - refine (to_bytes f b m 1498752 1494656 entryText Image Code _).
    intros i Bound. pose proof entry_size. unfold Offsets. lia.
  - split; [exact (loaded_constant f b m 1493478 _ Image ltac:(lia) ltac:(lia) Count)|].
    split; [exact (loaded_constant f b m 1493454 _ Image ltac:(lia) ltac:(lia) First)|].
    exact (loaded_constant f b m 1493446 _ Image ltac:(lia) ltac:(lia) Stride).
Qed.

Local Opaque W U.

Lemma read_constant b a k d bits xs src dst v :
  (List.length xs <= 15)%nat -> a + 3 = k ->
  (forall suffix, numericDecode (site b a) (xs ++ suffix) =
    Some (Mov64 (Reg dst) (RM (Mem (Addr src None 0))),3%nat)) ->
  load 8 (dmem d) (regs d src) = Some (U v) ->
  BytesAt (dmem d) (site b a) xs ->
  Step b a d bits k (setReg d dst v) bits.
Proof.
  intros Width Next Decode Read Code.
  refine (regular_step b a k d bits xs _ 3 _ _ Width Next Decode _ Code).
  intro. cbn [interp readOp readRM]. unfold readMem.
  assert (At : addr d (Addr src None 0) = regs d src).
  { unfold addr. cbn [base displacement index]. rewrite !Z.add_0_r, W_U. reflexivity. }
  rewrite At, Read, W_U, writeReg64. reflexivity.
Qed.

Lemma sum_address b a k d bits xs dst idx :
  (List.length xs <= 15)%nat -> a + 4 = k ->
  (forall suffix, numericDecode (site b a) (xs ++ suffix) =
    Some (Lea dst (Addr RAX (Some (idx,Sc1)) 0),4%nat)) ->
  BytesAt (dmem d) (site b a) xs ->
  Step b a d bits k (setReg d dst (add (regs d RAX) (regs d idx))) bits.
Proof.
  intros Width Next Decode Code.
  refine (regular_step b a k d bits xs _ 4 _ _ Width Next Decode _ Code).
  intro. cbn [interp]. unfold addr. cbn [base displacement index scaleZ].
  rewrite Z.add_0_r, Z.mul_1_l. reflexivity.
Qed.

Lemma slots_step b d bits :
  BytesAt (dmem d) (site b 1498765) skipSlots ->
  Step b 1498765 d bits (if test CE (status d) then 1498871 else 1498767) d bits.
Proof.
  intro Code. refine (conditional b 1498765 1498767 1498871 104 d bits skipSlots CE
    _ eq_refl eq_refl _ _ Code).
  - cbn [skipSlots List.length]. lia.
  - intro. reflexivity.
  - intro suffix. set (p := site b 1498765).
    change ((if X64Words.eqb (add (offset p 2) (W 104)) (add (offset p 2) (W 104))
      then Some (JumpIf CE EmptyString,2%nat) else None) = Some (JumpIf CE EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl.
Qed.

Definition counted b d bits :=
  tested (setReg (setReg d RAX (site b 1493478)) RBP (W 180)) RBP bits.

Lemma count_run b d bits :
  EntryAt (dmem d) b -> load 8 (dmem d) (site b 1493478) = Some (U (W 180)) ->
  drive outputExecute 4 (State d (site b 1498752)) bits =
    Some (State (counted b d bits) (site b 1498767),skip bits).
Proof.
  intros Code Count.
  set (p := setReg d RAX (site b 1493478)).
  set (n := setReg p RBP (W 180)).
  pose proof (lea_step b 1498752 1498759 d bits leaCount RAX (-5281) 1493478
    ltac:(cbn [leaCount List.length]; lia) eq_refl eq_refl
    ltac:(intro; reflexivity) ltac:(intro; reflexivity)
    (subbytes _ b 1498752 entryText 0 leaCount eq_refl Code)) as A.
  pose proof (read_constant b 1498759 1498762 p bits loadCount RAX RBP (W 180)
    ltac:(cbn [loadCount List.length]; lia) eq_refl ltac:(intro; reflexivity)
    Count (subbytes _ b 1498752 entryText 7 loadCount eq_refl Code)) as Read.
  pose proof (extra_step b 1498762 1498765 n bits testCount (TestSelf RBP) 3
    (counted b d bits) (skip bits) ltac:(cbn [testCount List.length]; lia)
    eq_refl ltac:(intro; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498752 entryText 10 testCount eq_refl Code)) as Test.
  pose proof (slots_step b (counted b d bits) (skip bits)
    (subbytes _ b 1498752 entryText 13 skipSlots eq_refl Code)) as Jump.
  assert (Nonzero : test CE (status (counted b d bits)) = false).
  { change ((U (W 180) =? 0) = false). rewrite U_W. reflexivity. }
  rewrite Nonzero in Jump.
  refine (link _ _ _ _ _ _ _ 3 _ _ A _).
  refine (link _ _ _ _ _ _ _ 2 _ _ Read _).
  refine (link _ _ _ _ _ _ _ 1 _ _ Test _).
  exact (link _ _ _ _ _ _ _ 0 _ _ Jump eq_refl).
Qed.

Definition loaded b d :=
  let a := setReg (setReg d RAX (site b 1493454)) RAX (W wordStart) in
  setReg (setReg a RCX (site b 1493446)) R12 (W stride).

Lemma constants_run b d bits :
  EntryAt (dmem d) b ->
  load 8 (dmem d) (site b 1493454) = Some (U (W 68719476736)) ->
  load 8 (dmem d) (site b 1493446) = Some (U (W 34359738368)) ->
  drive outputExecute 4 (State d (site b 1498767)) bits =
    Some (State (loaded b d) (site b 1498787),bits).
Proof.
  intros Code First Stride.
  set (p := setReg d RAX (site b 1493454)).
  set (n := setReg p RAX (W wordStart)).
  set (s := setReg n RCX (site b 1493446)).
  pose proof (lea_step b 1498767 1498774 d bits leaOffset RAX (-5320) 1493454
    ltac:(cbn [leaOffset List.length]; lia) eq_refl eq_refl
    ltac:(intro; reflexivity) ltac:(intro; reflexivity)
    (subbytes _ b 1498752 entryText 15 leaOffset eq_refl Code)) as A.
  pose proof (read_constant b 1498774 1498777 p bits loadOffset RAX RAX (W wordStart)
    ltac:(cbn [loadOffset List.length]; lia) eq_refl ltac:(intro; reflexivity)
    First (subbytes _ b 1498752 entryText 22 loadOffset eq_refl Code)) as Read.
  pose proof (lea_step b 1498777 1498784 n bits leaStride RCX (-5338) 1493446
    ltac:(cbn [leaStride List.length]; lia) eq_refl eq_refl
    ltac:(intro; reflexivity) ltac:(intro; reflexivity)
    (subbytes _ b 1498752 entryText 25 leaStride eq_refl Code)) as C.
  pose proof (read_constant b 1498784 1498787 s bits loadStride RCX R12 (W stride)
    ltac:(cbn [loadStride List.length]; lia) eq_refl ltac:(intro; reflexivity)
    Stride (subbytes _ b 1498752 entryText 32 loadStride eq_refl Code)) as Size.
  refine (link _ _ _ _ _ _ _ 3 _ _ A _).
  refine (link _ _ _ _ _ _ _ 2 _ _ Read _).
  refine (link _ _ _ _ _ _ _ 1 _ _ C _).
  exact (link _ _ _ _ _ _ _ 0 _ _ Size eq_refl).
Qed.

Definition initialHigh d :=
  setReg d R13 (add (regs d RAX) (regs d R12)).
Definition plusRegion d :=
  let x := regs d RCX in let y := regs d R13 in let v := add x y in
  setReg (setFlags d (addFlags x y v)) R13 v.
Definition initialLow d :=
  setReg d RBX (add (regs d RAX) (regs d RCX)).
Definition padded d :=
  let x := W 4194303 in let y := regs d RBX in let v := add x y in
  setReg (setFlags d (addFlags x y v)) RBX v.
Definition initialized d region :=
  padded (initialLow (plusRegion (setReg (initialHigh d) RCX region))).

Lemma add_region_step b d bits :
  BytesAt (dmem d) (site b 1498795) addRegion ->
  Step b 1498795 d bits 1498798 (plusRegion d) bits.
Proof.
  intro Code. refine (regular_step b 1498795 1498798 d bits addRegion
    (Bin Add (Reg R13) (RM (Reg RCX))) 3 _ _ _ eq_refl _ _ Code).
  - cbn [addRegion List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readOp]. rewrite !readReg64, writeReg64. reflexivity.
Qed.

Lemma pad_step b d bits :
  BytesAt (dmem d) (site b 1498802) padLow ->
  Step b 1498802 d bits 1498809 (padded d) bits.
Proof.
  intro Code. refine (regular_step b 1498802 1498809 d bits padLow
    (Bin Add (Reg RBX) (Imm 4194303)) 7 _ _ _ eq_refl _ _ Code).
  - cbn [padLow List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readOp]. rewrite readReg64, writeReg64. reflexivity.
Qed.

Lemma enter_step b d bits :
  BytesAt (dmem d) (site b 1498809) enterHint ->
  Step b 1498809 d bits 1498827 d bits.
Proof.
  intro Code.
  destruct (current_prefix 15 _ _ _ Code ltac:(cbn [enterHint List.length]; lia))
    as [suffix Window].
  set (p := site b 1498809).
  assert (Target : numericTarget p (enterHint ++ suffix) = add (offset p 2) (W 16))
    by reflexivity.
  assert (Decode : numericDecode p (enterHint ++ suffix) = Some (Jump EmptyString,2%nat)).
  { change ((if X64Words.eqb (add (offset p 2) (W 16)) (add (offset p 2) (W 16))
      then Some (Jump EmptyString,2%nat) else None) = Some (Jump EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl. }
  unfold Step. apply lift_step. unfold numericExecute. cbn [machine pc]. rewrite Window.
  fold p. rewrite Decode, Target. unfold p.
  rewrite (advance b 1498809 2 1498811 eq_refl),
    (X64OutputSteps.relocate b 1498811 16 1498827 eq_refl).
  reflexivity.
Qed.

Lemma bounds_run b d bits region :
  EntryAt (dmem d) b -> Slot d 0 region ->
  drive outputExecute 6 (State d (site b 1498787)) bits =
    Some (State (initialized d region) (site b 1498827),bits).
Proof.
  intros Code Region.
  set (p := initialHigh d).
  set (c := setReg p RCX region).
  set (h := plusRegion c).
  set (l := initialLow h).
  pose proof (sum_address b 1498787 1498791 d bits combineHigh R13 R12
    ltac:(cbn [combineHigh List.length]; lia) eq_refl ltac:(intro; reflexivity)
    (subbytes _ b 1498752 entryText 35 combineHigh eq_refl Code)) as High.
  pose proof (load_slot b 1498791 1498795 p bits readRegion 4 RCX 0 region
    ltac:(cbn [readRegion List.length]; lia) eq_refl ltac:(intro; reflexivity) Region
    (subbytes _ b 1498752 entryText 39 readRegion eq_refl Code)) as Read.
  pose proof (add_region_step b c bits
    (subbytes _ b 1498752 entryText 43 addRegion eq_refl Code)) as AddBase.
  pose proof (sum_address b 1498798 1498802 h bits combineLow RBX RCX
    ltac:(cbn [combineLow List.length]; lia) eq_refl ltac:(intro; reflexivity)
    (subbytes _ b 1498752 entryText 46 combineLow eq_refl Code)) as Low.
  pose proof (pad_step b l bits
    (subbytes _ b 1498752 entryText 50 padLow eq_refl Code)) as Pad.
  pose proof (enter_step b (initialized d region) bits
    (subbytes _ b 1498752 entryText 57 enterHint eq_refl Code)) as Enter.
  refine (link _ _ _ _ _ _ _ 5 _ _ High _).
  refine (link _ _ _ _ _ _ _ 4 _ _ Read _).
  refine (link _ _ _ _ _ _ _ 3 _ _ AddBase _).
  refine (link _ _ _ _ _ _ _ 2 _ _ Low _).
  refine (link _ _ _ _ _ _ _ 1 _ _ Pad _).
  exact (link _ _ _ _ _ _ _ 0 _ _ Enter eq_refl).
Qed.

Definition firstData b d bits region :=
  initialized (loaded b (counted b d bits)) region.

Lemma first_cursor b d bits base :
  Cursor base 0 (firstData b d bits (W base)).
Proof.
  split; [reflexivity|]. split.
  - change (add (W 4194303) (add (W wordStart) (W base)) =
      W (start base 0 + 4194303)).
    rewrite !AguaLGenLea.W_add_W. apply (f_equal W). unfold start. ring.
  - split.
    + change (add (W base) (add (W wordStart) (W stride)) =
        W (start base 0 + stride)).
      rewrite !AguaLGenLea.W_add_W. apply (f_equal W). unfold start. ring.
    + reflexivity.
Qed.

(** The five skipped bytes at RVA 1498811 are alignment padding. *)
Theorem enter f b d bits base :
  ImageAt f b (dmem d) -> EntryFile f -> Slot d 0 (W base) ->
  let out := firstData b d bits (W base) in
  drive loopExecute 14 (State d (site b 1498752)) bits =
    Some (State out (site b 1498827),skip bits) /\
  Cursor base 0 out /\ dmem out = dmem d /\
  regs out RSP = regs d RSP /\ regs out R14 = regs d R14 /\ regs out R15 = regs d R15.
Proof.
  intros Image File Region out.
  destruct (loaded_entry f b (dmem d) Image File) as (Code & Count & Offset & Stride).
  split.
  - pose proof (count_run b d bits Code Count) as First.
    pose proof (constants_run b (counted b d bits) (skip bits) Code Offset Stride) as Second.
    pose proof (bounds_run b (loaded b (counted b d bits)) (skip bits) (W base)
      Code Region) as Third.
    apply lift_original.
    exact (X64MainMoves.drive_more _ 4 10 _ _ _ _ _ _ First
      (X64MainMoves.drive_more _ 4 6 _ _ _ _ _ _ Second Third)).
  - split; [apply first_cursor|]. split; [reflexivity|].
    split; [reflexivity|split; reflexivity].
Qed.

End X64MainLoopEntry.
Print Assumptions X64MainLoopEntry.enter.
