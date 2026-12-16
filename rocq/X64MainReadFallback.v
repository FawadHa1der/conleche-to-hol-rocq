(** All of the first fstat failure, rejected file mode/size, and failed
    input mapping arrive here. The second struct stat lives at RSP+184,
    not RSP+40. Offsets from the CALL slot include the eight-byte RET. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64ELFMapping X64OutputExecution X64OutputSteps
  X64OutputFrame X64OutputCalls X64OutputPaths X64MainArgvReturn X64MainOpenReturn
  X64MainMapRoute X64MainMapReturn X64MainCloseDecode X64MainReadRequest
  AguaLPhysicalLayout AguaLPhysicalMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64ELFMapping X64OutputExecution X64OutputSteps
  X64OutputFrame X64OutputCalls X64OutputPaths X64MainArgvReturn X64MainOpenReturn
  X64MainMapRoute X64MainMapReturn X64MainCloseDecode X64MainReadRequest
  AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainReadFallback.

Definition savePath := [B 76; B 137; B 227].
Definition secondPtr := [B 72; B 141; B 180; B 36; B 184; B 0; B 0; B 0].
Definition secondDisp := [B 220; B 80; B 17; B 0].
Definition fallbackText := savePath ++ secondPtr ++ copyDescriptor ++ (B 232 :: secondDisp).
Definition FallbackAt m b := BytesAt m (site b 1498498) fallbackText.

Lemma fallback_loaded f b m :
  ImageAt f b m -> FileAt f 1494402 fallbackText -> FallbackAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1498498 1494402 fallbackText Image Code _).
  intros i Bound. change (i < 18)%nat in Bound. unfold Offsets. lia.
Qed.

Definition named d := setReg d RBX (regs d R12).
Definition statBuf d := offset (regs d RSP) 184.
Definition pointing d := setReg (named d) RSI (statBuf d).
Definition secondCall b d := callState (copied (pointing d)) (site b 1498516).

Definition SecondRequest f b sp jobs path desc out :=
  regs out RDI = W (lo32 (U desc)) /\ regs out RSI = address (sp+192) /\
  regs out RBX = path /\ regs out RBP = desc /\ regs out RSP = address sp /\
  load 8 (dmem out) (regs out RSP) = Some (U (site b 1498516)) /\
  load 8 (dmem out) (address (sp+40)) = Some (U jobs) /\ ImageAt f b (dmem out).

(** Shared by the second fstat and the allocator. *)
Definition BufferFrame b sp sent stop p :=
  RetFrame b sent stop p /\ regs stop RBP = regs sent RBP /\
  regs stop RBX = regs sent RBX /\
  load 8 (dmem stop) (address (sp+40)) = load 8 (dmem sent) (address (sp+40)).

Local Opaque W U load store closeExecute.

Lemma buffer_step b d bits :
  BytesAt (dmem d) (site b 1498501) secondPtr ->
  Step b 1498501 (named d) bits 1498509 (pointing d) bits.
Proof.
  intro Code. refine (regular_step b 1498501 1498509 (named d) bits secondPtr
    (Lea RSI (Addr RSP None 184)) 8 _ _ _ eq_refl _ _ Code).
  - cbn [secondPtr List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp]. unfold addr. cbn [base displacement index].
    rewrite Z.add_0_r. reflexivity.
Qed.

Lemma second_run b d bits :
  FallbackAt (dmem d) b -> Ready d ->
  drive closeExecute 4 (State d (site b 1498498)) bits =
    Some (State (secondCall b d) (site b 2633328),bits).
Proof.
  intros Code Free.
  pose proof (move64 b 1498498 1498501 d bits savePath RBX R12 eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498498 fallbackText 0 savePath eq_refl Code)
    ltac:(cbn [savePath List.length]; lia)) as Name.
  pose proof (buffer_step b d bits
    (subbytes _ b 1498498 fallbackText 3 secondPtr eq_refl Code)) as Buffer.
  pose proof (descriptor_step b 1498509 1498511 (pointing d) bits eq_refl
    (subbytes _ b 1498498 fallbackText 11 copyDescriptor eq_refl Code)) as FD.
  pose proof (direct_call b 1498511 1498516 2633328 1134812 (copied (pointing d)) bits secondDisp
    eq_refl eq_refl eq_refl eq_refl Free
    (subbytes _ b 1498498 fallbackText 13 (B 232 :: secondDisp) eq_refl Code)) as Call.
  refine (follow _ _ _ _ _ _ _ 3 _ _ (known _ _ _ _ _ _ _ Name) _).
  refine (follow _ _ _ _ _ _ _ 2 _ _ (known _ _ _ _ _ _ _ Buffer) _).
  refine (follow _ _ _ _ _ _ _ 1 _ _ (known _ _ _ _ _ _ _ FD) _).
  exact (follow _ _ _ _ _ _ _ 0 _ _ (known _ _ _ _ _ _ _ Call) eq_refl).
Qed.

Theorem fallback_request f b sp jobs path desc m d bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  FileAt f 1494402 fallbackText -> Fallback f b sp jobs path desc m d ->
  exists out, drive closeExecute 4 (State d (site b 1498498)) bits =
    Some (State out (site b 2633328),bits) /\
    SecondRequest f b sp jobs path desc out /\
    dmem out = store 8 m (address sp) (U (site b 1498516)).
Proof.
  intros Low Above Top File (FD & Name & Stack & Jobs & Mem & Image & Free).
  pose proof (stack_slot sp d Stack) as Pos.
  assert (At : statBuf d = address (sp+192)).
  { unfold statBuf. rewrite Stack, address_offset. apply (f_equal address). lia. }
  assert (Write : dmem (secondCall b d) =
    store 8 (dmem d) (address sp) (U (site b 1498516))) by (rewrite <- Pos; reflexivity).
  exists (secondCall b d). split; [exact (second_run b d bits (fallback_loaded _ _ _ Image File) Free)|].
  split; [|rewrite Write, Mem; reflexivity].
  split; [rewrite <- FD; reflexivity|]. split; [exact At|]. split; [exact Name|].
  split; [exact FD|]. split; [exact Pos|].
  split; [exact (@call_return_word (copied (pointing d)) (site b 1498516))|].
  split.
  - rewrite Write, store_preserves_disjoint_word by exact (apart sp Top). exact Jobs.
  - rewrite Write. apply keep_store; [exact Low|exact Above|lia|exact Image].
Qed.

End X64MainReadFallback.
Print Assumptions X64MainReadFallback.fallback_request.
