(** The caller keeps the complete linked text separate from its ABI
    footprint. Every reader placement condition follows by arithmetic on
    that same interval. This proof requires no image or execution premises. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64DeclineBytes X64DriverModeBytes
  X64SetupGuardBytes X64SetupStoreSequence X64SetupStoreDriver X64SetupTailBytes
  X64CheckerStoreImage X64CheckerStores X64EnterPrologueBytes X64CheckerCallBytes
  X64CheckerDispatch X64CheckModeBytes X64CheckModeFrame X64CheckModeEntry
  X64CheckACapBytes X64DriverCapCall X64DriverCapReturn X64CheckAPinBytes
  X64DriverPinStart X64PinLoopExit X64PresizeBytes X64PresizeState X64InternCallBytes
  X64DriverInternCall X64InternEntryBytes X64RomNamesBytes X64DriverRomNames
  X64RomNameBytes X64DriverAnonymous X64InternNanonBytes X64DriverNanonFind
  X64NanonFindBytes X64DriverNanonMiss X64NanonPushBytes X64DriverNanonReturn
  X64DriverRomChild X64RomParentBytes X64DriverRomParent X64RomWordBytes
  X64DriverRomWord X64AbiOverlay X64TextImage AguaLPhysicalLayout AguaLCheckerImage.
Import X64Words X64 X64Memory X64DeclineBytes X64DriverModeBytes
  X64SetupGuardBytes X64SetupStoreSequence X64SetupStoreDriver X64SetupTailBytes
  X64CheckerStoreImage X64CheckerStores X64EnterPrologueBytes X64CheckerCallBytes
  X64CheckerDispatch X64CheckModeBytes X64CheckModeFrame X64CheckModeEntry
  X64CheckACapBytes X64DriverCapCall X64DriverCapReturn X64CheckAPinBytes
  X64DriverPinStart X64PinLoopExit X64PresizeBytes X64PresizeState X64InternCallBytes
  X64DriverInternCall X64InternEntryBytes X64RomNamesBytes X64DriverRomNames
  X64RomNameBytes X64DriverAnonymous X64InternNanonBytes X64DriverNanonFind
  X64NanonFindBytes X64DriverNanonMiss X64NanonPushBytes X64DriverNanonReturn
  X64DriverRomChild X64RomParentBytes X64DriverRomParent X64RomWordBytes
  X64DriverRomWord X64AbiOverlay X64TextImage AguaLPhysicalLayout AguaLCheckerImage.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderPlacement.
Local Opaque wordModulus checkerText checkerGroups sequenceBytes.

Lemma reader_fits b :
  0 <= b -> 2633170 + b < wordModulus -> RomNamesFits b.
Proof. unfold RomNamesFits. lia. Qed.

Local Definition Separated b base size sp :=
  forall z, 1500476 + b <= z < 2633170 + b -> CodeOutside base size sp (W z).

Local Lemma text_separated b base size ip ni pp np sp :
  0 <= b -> 2633170 + b < wordModulus ->
  TextApart (1500476+b) (List.length checkerText) base size ip ni pp np sp ->
  Separated b base size sp.
Proof.
  intros Low High Apart z Range x Writable Same.
  specialize (Apart x (or_introl Writable)).
  rewrite checker_extent, <- Same, U_W in Apart.
  rewrite Z.mod_small in Apart by lia. lia.
Qed.

Local Lemma at_offset z i :
  offset (W z) i = W (z + Z.of_nat i).
Proof. unfold offset. rewrite U_W, W_add_mod. reflexivity. Qed.

Local Lemma text_window b base size sp z n :
  Separated b base size sp ->
  1500476 <= z /\ z + Z.of_nat n <= 2633170 ->
  forall i, (i < n)%nat -> CodeOutside base size sp (offset (W (b + z)) i).
Proof.
  intros Safe [Low High] i Bound.
  rewrite at_offset. apply Safe. lia.
Qed.

(** Only evaluate the literal interval bounds, keeping the checker
    image and the generated store sequence opaque. *)
Local Ltac literal_bounds :=
  split; apply (proj1 (Z.leb_le _ _)); vm_compute; reflexivity.

Local Lemma setup_extent :
  Z.of_nat (List.length (sequenceBytes checkerGroups ++ tailBytes)) = 87922.
Proof.
  rewrite List.length_app, Nat2Z.inj_add, checker_store_extent.
  vm_compute. reflexivity.
Qed.

Local Lemma setup_placement b base size sp :
  Separated b base size sp ->
  CodePlacement b base size sp checkerGroups tailBytes.
Proof.
  intros Safe q x Code Region.
  assert (Outside : CodeOutside base size sp q).
  { destruct Code as [(i & Bound & PC)|[(i & Bound & PC)|[(i & Bound & PC)|(i & Bound & PC)]]];
      subst q.
    - unfold imagePC, startVirtual. apply Safe. lia.
    - rewrite mode_address. apply Safe. lia.
    - rewrite guard_address. apply Safe. lia.
    - apply Nat2Z.inj_lt in Bound. rewrite setup_extent in Bound.
      rewrite guard_address, at_offset. apply Safe. lia. }
  apply (Outside x). lia.
Qed.

Local Lemma check_tail b : checkModePC b 56 = W (b + 1844324).
Proof. unfold checkModePC, checkPC. rewrite at_offset. f_equal. lia. Qed.

Local Lemma pin_start_pc b : afterCapCall b = W (b + 1844449).
Proof. unfold afterCapCall, capOffset, checkAPC. rewrite at_offset. f_equal. lia. Qed.

Local Lemma intern_start_pc b : afterPresizeCall b = W (b + 1844626).
Proof. unfold afterPresizeCall, pinOffset. rewrite pin_start_pc, at_offset. f_equal. lia. Qed.

Local Lemma push_limit i : PushRange i -> (i < 2893)%nat.
Proof.
  intros [Head|[_ Tail]]; [|exact Tail].
  refine (Nat.lt_le_trans i 363 2893 Head _).
  apply (proj1 (Nat.leb_le _ _)). vm_compute. reflexivity.
Qed.

(** All of ca_f_rom_name up to the adjacent ca_f_rom_names_to entry.
    This also covers gaps between the individual reader blocks. *)
Theorem reader_span b base size ip ni pp np sp :
  0 <= b -> 2633170 + b < wordModulus ->
  TextApart (1500476+b) (List.length checkerText) base size ip ni pp np sp ->
  forall i, (i < 953)%nat -> CodeOutside base size sp (romNameOffset b i).
Proof.
  intros Low High Apart.
  exact (text_window b base size sp 2436475 953
    (text_separated b base size ip ni pp np sp Low High Apart) ltac:(literal_bounds)).
Qed.

Theorem reader_placement b base size ip ni pp np sp :
  0 <= b -> 2633170 + b < wordModulus ->
  TextApart (1500476+b) (List.length checkerText) base size ip ni pp np sp ->
  CodePlacement b base size sp checkerGroups tailBytes /\
  DispatchPlacement b base size sp /\
  ModeCodeOutside b base size sp /\
  CapPlacement b base size sp /\
  BodyPlacement b base size sp /\
  PinPlacement b base size sp /\
  TotalPlacement b base size sp /\
  InternPlacement b base size sp /\
  InternEntryPlacement b base size sp /\
  RomNamesPlacement b base size sp /\
  ReaderPlacement b base size sp /\
  NanonPlacement b base size sp /\
  NanonFindPlacement b base size sp /\
  PushPlacement b base size sp /\
  ChildTailPlacement b base size sp /\
  ParentPlacement b base size sp /\
  WordPlacement b base size sp.
Proof.
  intros Low High Apart.
  pose proof (text_separated b base size ip ni pp np sp Low High Apart) as Safe.
  split; [exact (setup_placement b base size sp Safe)|].
  split.
  { intros i x Bound.
    exact (text_window b base size sp 1763474 62 Safe ltac:(literal_bounds) i Bound x). }
  split.
  { split.
    - exact (text_window b base size sp 1844268 31 Safe ltac:(literal_bounds)).
    - intros i Bound. rewrite check_tail.
      exact (text_window b base size sp 1844324 33 Safe ltac:(literal_bounds) i Bound). }
  split; [exact (text_window b base size sp 1844407 42 Safe ltac:(literal_bounds))|].
  split; [exact (text_window b base size sp 1825663 6615 Safe ltac:(literal_bounds))|].
  split.
  { intros i Bound. unfold pinOffset. rewrite pin_start_pc.
    exact (text_window b base size sp 1844449 177 Safe ltac:(literal_bounds) i Bound). }
  split; [exact (text_window b base size sp 2382393 804 Safe ltac:(literal_bounds))|].
  split.
  { intros i Bound. unfold internOffset. rewrite intern_start_pc.
    exact (text_window b base size sp 1844626 20 Safe ltac:(literal_bounds) i Bound). }
  split; [exact (text_window b base size sp 2125256 71 Safe ltac:(literal_bounds))|].
  split; [exact (text_window b base size sp 2437428 166 Safe ltac:(literal_bounds))|].
  split; [exact (text_window b base size sp 2436475 148 Safe ltac:(literal_bounds))|].
  split; [exact (text_window b base size sp 2122744 305 Safe ltac:(literal_bounds))|].
  split; [exact (text_window b base size sp 2249481 351 Safe ltac:(literal_bounds))|].
  split.
  { intros i Bound.
    exact (text_window b base size sp 2249832 2893 Safe ltac:(literal_bounds) i (push_limit i Bound)). }
  split.
  { intros i [_ Bound].
    exact (reader_span b base size ip ni pp np sp Low High Apart i Bound). }
  split.
  - intros i [_ Bound].
    exact (text_window b base size sp 2436475 202 Safe ltac:(literal_bounds) i Bound).
  - intros i [_ Bound].
    exact (text_window b base size sp 2436475 279 Safe ltac:(literal_bounds) i Bound).
Qed.
End X64ReaderPlacement.
