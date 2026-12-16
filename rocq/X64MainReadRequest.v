(** Start at the common inlined read call site. Pointer and lengths
    here are machine words, with no assertion of successful allocation. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Proofs
  X64CallHoare X64SetupStoreBytes X64ExecutionBound X64ELFMapping X64OutputExecution
  X64OutputSteps X64OutputFrame X64OutputCalls X64OutputPaths X64MainTest32
  X64MainDec32 X64MainOpenReturn X64MainMapRoute X64MainMapReturn
  X64MainCloseDecode X64MainClose AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Proofs
  X64CallHoare X64SetupStoreBytes X64ExecutionBound X64ELFMapping X64OutputExecution
  X64OutputSteps X64OutputFrame X64OutputCalls X64OutputPaths X64MainTest32
  X64MainDec32 X64MainOpenReturn X64MainMapRoute X64MainMapReturn
  X64MainCloseDecode X64MainClose AguaLPhysicalLayout.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainReadRequest.

Definition destPtr := [B 75; B 141; B 52; B 55].
Definition capacity := [B 76; B 137; B 234].
Definition remaining := [B 76; B 41; B 242].
Definition readDisp := [B 191; B 80; B 17; B 0].
Definition readText := destPtr ++ capacity ++ remaining ++ copyDescriptor ++ (B 232 :: readDisp).
Definition ReadAt m b := BytesAt m (site b 1498592) readText.

Lemma read_loaded f b m :
  ImageAt f b m -> FileAt f 1494496 readText -> ReadAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1498592 1494496 readText Image Code _).
  intros i Bound. change (i < 17)%nat in Bound. unfold Offsets. lia.
Qed.

Definition setPtr d := setReg d RSI (add (regs d R15) (regs d R14)).
Definition setCap d := setReg (setPtr d) RDX (regs d R13).
Definition subtractUsed d :=
  let x := regs d RDX in let y := regs d R14 in let v := sub x y in
  setReg (setFlags d (subFlags x y v)) RDX v.
Definition readArgs d := copied (subtractUsed (setCap d)).
Definition readCall b d := callState (readArgs d) (site b 1498609).

Definition ReadRequest f b sp jobs desc cap size ptr out :=
  regs out RDI = W (lo32 (U desc)) /\ regs out RSI = add ptr size /\
  regs out RDX = sub cap size /\ regs out RBP = desc /\ regs out R13 = cap /\
  regs out R14 = size /\ regs out R15 = ptr /\ regs out RSP = address sp /\
  load 8 (dmem out) (regs out RSP) = Some (U (site b 1498609)) /\
  load 8 (dmem out) (address (sp+40)) = Some (U jobs) /\ ImageAt f b (dmem out).

Local Opaque W U load store closeExecute.

Lemma pointer_step b d bits :
  BytesAt (dmem d) (site b 1498592) destPtr ->
  Step b 1498592 d bits 1498596 (setPtr d) bits.
Proof.
  intro Code. refine (regular_step b 1498592 1498596 d bits destPtr
    (Lea RSI (Addr R15 (Some (R14,Sc1)) 0)) 4 _ _ _ eq_refl _ _ Code).
  - cbn [destPtr List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp]. unfold addr. cbn [base displacement index scaleZ].
    rewrite Z.add_0_r, Z.mul_1_l. reflexivity.
Qed.

Lemma room_step b d bits :
  BytesAt (dmem d) (site b 1498599) remaining ->
  Step b 1498599 d bits 1498602 (subtractUsed d) bits.
Proof.
  intro Code. refine (regular_step b 1498599 1498602 d bits remaining
    (Bin Sub (Reg RDX) (RM (Reg R14))) 3 _ _ _ eq_refl _ _ Code).
  - cbn [remaining List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readOp]. rewrite !readReg64, writeReg64. reflexivity.
Qed.

Lemma descriptor_step b a k d bits :
  a + 2 = k -> BytesAt (dmem d) (site b a) copyDescriptor ->
  Step b a d bits k (copied d) bits.
Proof.
  intros Next Code. refine (regular_step b a k d bits copyDescriptor
    (Mov32 (Reg RDI) (Reg RBP)) 2 _ _ _ Next _ _ Code).
  - cbn [copyDescriptor List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readRM]. rewrite writeReg32_zero_extends.
    change (2 ^ (8 * Z.of_nat 4)) with 4294967296.
    pose proof (low_word _ (low_range d RBP)) as Same.
    unfold low, lo32 in Same. rewrite Same. reflexivity.
Qed.

Lemma read_run b d bits :
  ReadAt (dmem d) b -> Ready d ->
  drive closeExecute 5 (State d (site b 1498592)) bits =
    Some (State (readCall b d) (site b 2633392),bits).
Proof.
  intros Code Free.
  pose proof (pointer_step b d bits
    (subbytes _ b 1498592 readText 0 destPtr eq_refl Code)) as Ptr.
  pose proof (move64 b 1498596 1498599 (setPtr d) bits capacity RDX R13 eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498592 readText 4 capacity eq_refl Code)
    ltac:(cbn [capacity List.length]; lia)) as Cap.
  pose proof (room_step b (setCap d) bits
    (subbytes _ b 1498592 readText 7 remaining eq_refl Code)) as Left.
  pose proof (descriptor_step b 1498602 1498604 (subtractUsed (setCap d)) bits eq_refl
    (subbytes _ b 1498592 readText 10 copyDescriptor eq_refl Code)) as Desc.
  pose proof (direct_call b 1498604 1498609 2633392 1134783 (readArgs d) bits readDisp
    eq_refl eq_refl eq_refl eq_refl Free
    (subbytes _ b 1498592 readText 12 (B 232 :: readDisp) eq_refl Code)) as Call.
  refine (follow _ _ _ _ _ _ _ 4 _ _ (known _ _ _ _ _ _ _ Ptr) _).
  refine (follow _ _ _ _ _ _ _ 3 _ _ (known _ _ _ _ _ _ _ Cap) _).
  refine (follow _ _ _ _ _ _ _ 2 _ _ (known _ _ _ _ _ _ _ Left) _).
  refine (follow _ _ _ _ _ _ _ 1 _ _ (known _ _ _ _ _ _ _ Desc) _).
  exact (follow _ _ _ _ _ _ _ 0 _ _ (known _ _ _ _ _ _ _ Call) eq_refl).
Qed.

Theorem read_request f b sp jobs desc cap size ptr d bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  FileAt f 1494496 readText -> InputReady f b sp jobs size ptr d ->
  regs d RBP = desc -> regs d R13 = cap ->
  exists out, drive closeExecute 5 (State d (site b 1498592)) bits =
    Some (State out (site b 2633392),bits) /\
    ReadRequest f b sp jobs desc cap size ptr out /\
    dmem out = store 8 (dmem d) (address sp) (U (site b 1498609)).
Proof.
  intros Low Above Top File (Len & Ptr & Stack & Jobs & Image & Free) FD Cap.
  pose proof (stack_slot sp d Stack) as Pos.
  assert (Write : dmem (readCall b d) = store 8 (dmem d) (address sp) (U (site b 1498609)))
    by (rewrite <- Pos; reflexivity).
  exists (readCall b d). split; [exact (read_run b d bits (read_loaded _ _ _ Image File) Free)|].
  split; [|exact Write].
  split; [rewrite <- FD; reflexivity|]. split; [rewrite <- Ptr, <- Len; reflexivity|].
  split; [rewrite <- Cap, <- Len; reflexivity|]. split; [exact FD|].
  split; [exact Cap|]. split; [exact Len|]. split; [exact Ptr|]. split; [exact Pos|].
  split; [exact (@call_return_word (readArgs d) (site b 1498609))|].
  split.
  - rewrite Write, store_preserves_disjoint_word by exact (apart sp Top). exact Jobs.
  - rewrite Write. apply keep_store; [exact Low|exact Above|lia|exact Image].
Qed.

End X64MainReadRequest.
Print Assumptions X64MainReadRequest.read_request.
