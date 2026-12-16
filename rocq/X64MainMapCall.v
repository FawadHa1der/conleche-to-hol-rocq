(** Assemble the six user-space arguments of mmap. The fifth
    argument is the dword copy of EBP, and the offset is zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Proofs
  X64CallHoare X64SetupStoreBytes X64ExecutionBound X64PrintGuard X64OutputExecution
  X64OutputSteps X64OutputFrame X64OutputCalls X64OutputPaths X64MainTest32
  X64MainDec32 X64MainOpenReturn X64MainMapDecode X64MainMapGuard AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Proofs
  X64CallHoare X64SetupStoreBytes X64ExecutionBound X64PrintGuard X64OutputExecution
  X64OutputSteps X64OutputFrame X64OutputCalls X64OutputPaths X64MainTest32
  X64MainDec32 X64MainOpenReturn X64MainMapDecode X64MainMapGuard AguaLPhysicalLayout.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainMapCall.

Definition fdArg d := setReg d R8 (W (low d RBP)).
Definition firstFour d (bits : Bits) :=
  let a := narrowResult d RDI 0 (bits 0%nat) in
  let n := setReg a RSI (regs a R14) in
  setReg (setReg n RDX (W 1)) RCX (W 2).
Definition mapArgs d bits :=
  narrowResult (fdArg (firstFour d bits)) R9 0 (skip bits 0%nat).
Definition mapCall b d bits := callState (mapArgs d bits) (site b 1498470).

Definition MapRequest f b sp jobs path desc size out :=
  regs out RDI = W 0 /\ regs out RSI = size /\
  regs out RDX = W 1 /\ regs out RCX = W 2 /\
  regs out R8 = W (lo32 (U desc)) /\ regs out R9 = W 0 /\
  regs out RBP = desc /\ regs out R12 = path /\ regs out R14 = size /\
  regs out RSP = address sp /\
  load 8 (dmem out) (regs out RSP) = Some (U (site b 1498470)) /\
  load 8 (dmem out) (address (sp+40)) = Some (U jobs) /\
  ImageAt f b (dmem out).

Local Opaque W U load store mapExecute.

Lemma descriptor_step b d bits :
  BytesAt (dmem d) (site b 1498459) mapFd ->
  Step b 1498459 d bits 1498462 (fdArg d) bits.
Proof.
  intro Code. refine (regular_step b 1498459 1498462 d bits mapFd
    (Mov32 (Reg R8) (Reg RBP)) 3 _ _ _ eq_refl _ _ Code).
  - cbn [mapFd List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readRM]. rewrite writeReg32_zero_extends.
    change (2 ^ (8 * Z.of_nat 4)) with 4294967296.
    pose proof (low_word _ (low_range d RBP)) as Same.
    unfold low, lo32 in Same. rewrite Same. reflexivity.
Qed.

Theorem map_call b d bits : MapAt (dmem d) b -> Ready d ->
  drive mapExecute 7 (State d (site b 1498444)) bits =
    Some (State (mapCall b d bits) (site b 2633344),skip (skip bits)).
Proof.
  intros Code Space.
  set (a := narrowResult d RDI 0 (bits 0%nat)).
  set (n := setReg a RSI (regs a R14)).
  set (prot := setReg n RDX (W 1)).
  set (four := firstFour d bits).
  pose proof (extra_step b 1498444 1498446 d bits noAddress (Zero32 RDI) 2 a (skip bits)
    ltac:(cbn [noAddress List.length]; lia) eq_refl ltac:(intro; reflexivity)
    ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498409 mapText 35 noAddress eq_refl Code)) as AddrStep.
  pose proof (move64 b 1498446 1498449 a (skip bits) lengthArg RSI R14 eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498409 mapText 37 lengthArg eq_refl Code)
    ltac:(cbn [lengthArg List.length]; lia)) as Len.
  pose proof (extra_step b 1498449 1498454 n (skip bits) protRead (Imm32 RDX 1) 5 prot (skip bits)
    ltac:(cbn [protRead List.length]; lia) eq_refl ltac:(intro; reflexivity)
    ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498409 mapText 40 protRead eq_refl Code)) as Protect.
  pose proof (extra_step b 1498454 1498459 prot (skip bits) mapPrivate (Imm32 RCX 2) 5 four (skip bits)
    ltac:(cbn [mapPrivate List.length]; lia) eq_refl ltac:(intro; reflexivity)
    ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498409 mapText 45 mapPrivate eq_refl Code)) as Kind.
  pose proof (descriptor_step b four (skip bits)
    (subbytes _ b 1498409 mapText 50 mapFd eq_refl Code)) as Descriptor.
  pose proof (scalar_step b 1498462 1498465 (fdArg four) (skip bits)
    noOffset (ScalarExtra (Zero32 R9)) 3 (mapArgs d bits) (skip (skip bits))
    ltac:(cbn [noOffset List.length]; lia) eq_refl
    ltac:(intro; unfold Fresh; repeat split; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498409 mapText 53 noOffset eq_refl Code)) as Offset.
  pose proof (direct_call b 1498465 1498470 2633344 1134874 (mapArgs d bits)
    (skip (skip bits)) mapDisp eq_refl eq_refl eq_refl eq_refl Space
    (subbytes _ b 1498409 mapText 56 (B 232 :: mapDisp) eq_refl Code)) as Call.
  refine (chain _ _ _ _ _ _ _ 6 _ _ (ordinary _ _ _ _ _ _ _ AddrStep) _).
  refine (chain _ _ _ _ _ _ _ 5 _ _ (ordinary _ _ _ _ _ _ _ Len) _).
  refine (chain _ _ _ _ _ _ _ 4 _ _ (ordinary _ _ _ _ _ _ _ Protect) _).
  refine (chain _ _ _ _ _ _ _ 3 _ _ (ordinary _ _ _ _ _ _ _ Kind) _).
  refine (chain _ _ _ _ _ _ _ 2 _ _ (ordinary _ _ _ _ _ _ _ Descriptor) _).
  refine (chain _ _ _ _ _ _ _ 1 _ _ Offset _).
  exact (chain _ _ _ _ _ _ _ 0 _ _ (ordinary _ _ _ _ _ _ _ Call) eq_refl).
Qed.

Lemma map_regs b d bits :
  let out := mapCall b d bits in
  regs out RDI = W 0 /\ regs out RSI = regs d R14 /\
  regs out RDX = W 1 /\ regs out RCX = W 2 /\
  regs out R8 = W (lo32 (U (regs d RBP))) /\ regs out R9 = W 0 /\
  regs out RBP = regs d RBP /\ regs out R12 = regs d R12 /\
  regs out R14 = regs d R14 /\ regs out RSP = callSP d.
Proof.
  cbn zeta. unfold mapCall. rewrite call_stack, !call_register by discriminate.
  unfold mapArgs, fdArg, firstFour, narrowResult, low.
  cbn [regs setReg setFlags]. repeat split; reflexivity.
Qed.

Theorem send f b sp jobs path desc size d bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  ImageAt f b (dmem d) -> MapAt (dmem d) b -> Ready d -> callSP d = address sp ->
  regs d RBP = desc -> regs d R12 = path -> regs d R14 = size ->
  load 8 (dmem d) (address (sp+40)) = Some (U jobs) ->
  exists out, drive mapExecute 7 (State d (site b 1498444)) bits =
    Some (State out (site b 2633344),skip (skip bits)) /\
    MapRequest f b sp jobs path desc size out /\
    dmem out = store 8 (dmem d) (address sp) (U (site b 1498470)).
Proof.
  intros Low Above Fit Image Code Free Slot BP Path Size Jobs.
  assert (Mem : dmem (mapCall b d bits) =
    store 8 (dmem d) (address sp) (U (site b 1498470))) by (rewrite <- Slot; reflexivity).
  exists (mapCall b d bits). split; [exact (map_call b d bits Code Free)|].
  split; [|exact Mem].
  pose proof (map_regs b d bits) as Args. cbn zeta in Args.
  rewrite BP, Path, Size, Slot in Args.
  destruct Args as (A & B1 & C & D & E & F & G & H & I & J).
  split; [exact A|]. split; [exact B1|]. split; [exact C|]. split; [exact D|].
  split; [exact E|]. split; [exact F|]. split; [exact G|]. split; [exact H|].
  split; [exact I|]. split; [exact J|].
  split; [exact (@call_return_word (mapArgs d bits) (site b 1498470))|].
  split.
  - rewrite Mem, store_preserves_disjoint_word by exact (X64MainOpenReturn.apart sp Fit).
    exact Jobs.
  - rewrite Mem. apply keep_store; [exact Low|exact Above|lia|exact Image].
Qed.

End X64MainMapCall.
Print Assumptions X64MainMapCall.send.
