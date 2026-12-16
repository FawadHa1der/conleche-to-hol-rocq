(** Inlined buffered input. A nonnegative read result advances R14,
    with zero taking the close path. Short positive reads go to the
    capacity test. No assumption that any service actually returns EOF. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping
  X64OutputExecution X64OutputSteps X64OutputFrame X64OutputCalls X64OutputDispatch
  X64OutputReturn X64MainArgvReturn X64MainTest32 X64MainDec32 X64MainOpenReturn
  X64MainMapDecode X64MainMapReturn X64MainCloseDecode X64MainClose X64MainReadRequest
  AguaLPhysicalLayout AguaLCompilerCmp.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping
  X64OutputExecution X64OutputSteps X64OutputFrame X64OutputCalls X64OutputDispatch
  X64OutputReturn X64MainArgvReturn X64MainTest32 X64MainDec32 X64MainOpenReturn
  X64MainMapDecode X64MainMapReturn X64MainCloseDecode X64MainClose X64MainReadRequest
  AguaLPhysicalLayout.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainReadEOF.

Definition testRead := [B 72; B 133; B 192].
Definition jumpCount := [B 121; B 57].
Definition addCount := [B 73; B 1; B 198].
Definition jumpEnd := [B 116; B 11].
Definition endDisp := [B 71; B 80; B 17; B 0].
Definition signText := testRead ++ jumpCount.
Definition countText := addCount ++ testRead ++ jumpEnd.
Definition endText := copyDescriptor ++ (B 232 :: endDisp).
Definition EndFile f := FileAt f 1494513 signText /\ FileAt f 1494575 countText /\
  FileAt f 1494594 endText.
Definition EndAt m b := BytesAt m (site b 1498609) signText /\
  BytesAt m (site b 1498671) countText /\ BytesAt m (site b 1498690) endText.

Lemma end_loaded f b m : ImageAt f b m -> EndFile f -> EndAt m b.
Proof.
  intros Image (A & B1 & C). split.
  - refine (to_bytes f b m 1498609 1494513 signText Image A _).
    intros i Bound. change (i < 5)%nat in Bound. unfold Offsets. lia.
  - split.
    + refine (to_bytes f b m 1498671 1494575 countText Image B1 _).
      intros i Bound. change (i < 8)%nat in Bound. unfold Offsets. lia.
    + refine (to_bytes f b m 1498690 1494594 endText Image C _).
      intros i Bound. change (i < 7)%nat in Bound. unfold Offsets. lia.
Qed.

Definition advanced d :=
  let x := regs d RAX in let y := regs d R14 in let v := add x y in
  setReg (setFlags d (addFlags x y v)) R14 v.
Definition afterRead d bits := tested (advanced (tested d RAX bits)) RAX (skip bits).
Definition endCall b d := callState (copied d) (site b 1498697).

Local Opaque W U load store closeExecute.

Lemma sign_step b d bits :
  BytesAt (dmem d) (site b 1498612) jumpCount ->
  Step b 1498612 d bits (if test CNS (status d) then 1498671 else 1498614) d bits.
Proof.
  intro Code. refine (conditional b 1498612 1498614 1498671 57 d bits jumpCount CNS
    _ eq_refl eq_refl _ _ Code).
  - cbn [jumpCount List.length]. lia.
  - intro. reflexivity.
  - intro suffix. set (p := site b 1498612).
    change ((if X64Words.eqb (add (offset p 2) (W 57)) (add (offset p 2) (W 57))
      then Some (JumpIf CNS EmptyString,2%nat) else None) =
      Some (JumpIf CNS EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl.
Qed.

Lemma eof_step b d bits :
  BytesAt (dmem d) (site b 1498677) jumpEnd ->
  Step b 1498677 d bits (if test CE (status d) then 1498690 else 1498679) d bits.
Proof.
  intro Code. refine (conditional b 1498677 1498679 1498690 11 d bits jumpEnd CE
    _ eq_refl eq_refl _ _ Code).
  - cbn [jumpEnd List.length]. lia.
  - intro. reflexivity.
  - intro suffix. set (p := site b 1498677).
    change ((if X64Words.eqb (add (offset p 2) (W 11)) (add (offset p 2) (W 11))
      then Some (JumpIf CE EmptyString,2%nat) else None) =
      Some (JumpIf CE EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl.
Qed.

Lemma add_step b d bits :
  BytesAt (dmem d) (site b 1498671) addCount ->
  Step b 1498671 d bits 1498674 (advanced d) bits.
Proof.
  intro Code. refine (regular_step b 1498671 1498674 d bits addCount
    (Bin Add (Reg R14) (RM (Reg RAX))) 3 _ _ _ eq_refl _ _ Code).
  - cbn [addCount List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readOp]. rewrite !readReg64, writeReg64. reflexivity.
Qed.

Lemma read_result b d bits :
  EndAt (dmem d) b -> 0 <= X64Words.S (regs d RAX) ->
  drive closeExecute 5 (State d (site b 1498609)) bits =
    Some (State (afterRead d bits)
      (site b (if U (regs d RAX) =? 0 then 1498690 else 1498679)),skip (skip bits)).
Proof.
  intros (Sign & Count & _) Ok.
  set (a := tested d RAX bits).
  pose proof (extra_step b 1498609 1498612 d bits testRead (TestSelf RAX) 3 a (skip bits)
    ltac:(cbn [testRead List.length]; lia) eq_refl ltac:(intro; reflexivity)
    ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498609 signText 0 testRead eq_refl Sign)) as Test.
  pose proof (sign_step b a (skip bits)
    (subbytes _ b 1498609 signText 3 jumpCount eq_refl Sign)) as Jump.
  assert (Success : test CNS (status a) = true).
  { change (negb (msb (regs d RAX)) = true).
    rewrite AguaLCompilerCmp.msb_signed, (proj2 (Z.ltb_ge _ _) Ok). reflexivity. }
  rewrite Success in Jump.
  pose proof (add_step b a (skip bits)
    (subbytes _ b 1498671 countText 0 addCount eq_refl Count)) as Advance.
  pose proof (extra_step b 1498674 1498677 (advanced a) (skip bits) testRead (TestSelf RAX) 3
    (afterRead d bits) (skip (skip bits)) ltac:(cbn [testRead List.length]; lia)
    eq_refl ltac:(intro; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498671 countText 3 testRead eq_refl Count)) as Test2.
  pose proof (eof_step b (afterRead d bits) (skip (skip bits))
    (subbytes _ b 1498671 countText 6 jumpEnd eq_refl Count)) as EOF.
  apply lift_map, lift_argv, lift_scalar.
  refine (link _ _ _ _ _ _ _ 4 _ _ Test _).
  refine (link _ _ _ _ _ _ _ 3 _ _ Jump _).
  refine (link _ _ _ _ _ _ _ 2 _ _ Advance _).
  refine (link _ _ _ _ _ _ _ 1 _ _ Test2 _).
  exact (link _ _ _ _ _ _ _ 0 _ _ EOF eq_refl).
Qed.

Lemma end_call b d bits :
  EndAt (dmem d) b -> Ready d ->
  drive closeExecute 2 (State d (site b 1498690)) bits =
    Some (State (endCall b d) (site b 2633360),bits).
Proof.
  intros (_ & _ & Code) Free.
  pose proof (descriptor_step b 1498690 1498692 d bits eq_refl
    (subbytes _ b 1498690 endText 0 copyDescriptor eq_refl Code)) as Pass.
  pose proof (direct_call b 1498692 1498697 2633360 1134663 (copied d) bits endDisp
    eq_refl eq_refl eq_refl eq_refl Free
    (subbytes _ b 1498690 endText 2 (B 232 :: endDisp) eq_refl Code)) as Call.
  apply lift_map, lift_argv, lift_scalar.
  refine (link _ _ _ _ _ _ _ 1 _ _ Pass _).
  exact (link _ _ _ _ _ _ _ 0 _ _ Call eq_refl).
Qed.

Definition ReadFrame b sp sent stop p :=
  CloseFrame b sp sent stop p /\ regs stop RBP = regs sent RBP /\
  regs stop R13 = regs sent R13.

(** Prove the close call for an abstract state. The concrete read
    result changes R14 and flags, but not memory, RBP, R15 or RSP. *)
Lemma close_after_read f b sp jobs desc size ptr a :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  callSP a = address sp -> regs a RBP = desc -> regs a R14 = size -> regs a R15 = ptr ->
  load 8 (dmem a) (address (sp+40)) = Some (U jobs) -> ImageAt f b (dmem a) ->
  CloseAtCall false f b sp jobs desc size ptr (endCall b a) /\
  dmem (endCall b a) = store 8 (dmem a) (address sp) (U (site b 1498697)).
Proof.
  intros Low Above Top Pos FD Next Ptr Saved Loaded.
  assert (Write : dmem (endCall b a) = store 8 (dmem a) (address sp) (U (site b 1498697))).
  { change (store 8 (dmem a) (callSP a) (U (site b 1498697)) =
      store 8 (dmem a) (address sp) (U (site b 1498697))). rewrite Pos. reflexivity. }
  split; [|exact Write].
  split; [exact (f_equal (fun w => W (lo32 (U w))) FD)|].
  split; [exact Next|]. split; [exact Ptr|]. split; [exact Pos|].
  split; [exact (@call_return_word (copied a) (site b 1498697))|]. split.
  - rewrite Write, store_preserves_disjoint_word by exact (apart sp Top). exact Saved.
  - rewrite Write. apply keep_store; [exact Low|exact Above|lia|exact Loaded].
Qed.

Local Opaque endCall.

Theorem read_return f b sp jobs desc cap size ptr sent stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  EndFile f -> ReadRequest f b sp jobs desc cap size ptr sent ->
  ReadFrame b sp sent stop p -> 0 <= X64Words.S (regs stop RAX) ->
  (regs stop RAX = W 0 ->
    exists out, drive closeExecute 8 (State stop p) bits =
      Some (State out (site b 2633360),skip (skip bits)) /\
      CloseAtCall false f b sp jobs desc size ptr out /\
      dmem out = store 8 (dmem stop) (address sp) (U (site b 1498697))) /\
  (regs stop RAX <> W 0 ->
    exists out, drive closeExecute 6 (State stop p) bits =
      Some (State out (site b 1498679),skip (skip bits)) /\
      InputReady f b sp jobs (add (regs stop RAX) size) ptr out /\
      regs out R13 = cap /\ regs out RBP = desc /\ dmem out = dmem stop).
Proof.
  intros Low Above Top File (_ & _ & _ & FD & Cap & Len & Ptr & Slot & Return & Jobs & Image)
    (Preserved & KeepFD & KeepCap) Ok.
  destruct Preserved as (Frame & KeepLen & KeepPtr & KeepJobs).
  destruct (popped f b sent stop p (site b 1498609) bits Image Return Frame)
    as (Ret & Loaded & Push & Word).
  set (d := retData stop). set (a := afterRead d bits).
  pose proof (end_loaded _ _ _ Loaded File) as Code.
  pose proof (read_result b d bits Code Ok) as Result.
  pose proof (X64MainMoves.drive_more closeExecute 1 5 _ _ _ _ _ _
    (lift_map _ _ _ _ (lift_argv _ _ _ _ (lift_test _ _ _ _ Ret))) Result) as Run.
  change (regs d RAX) with (regs stop RAX) in Run.
  assert (Free : Ready a).
  { change (exists x, load 8 (dmem stop) (callSP (retData stop)) = Some x).
    rewrite Push. exists (U (site b 1498609)). exact Word. }
  assert (Pos : callSP a = address sp) by exact (eq_trans Push Slot).
  assert (Saved : load 8 (dmem stop) (address (sp+40)) = Some (U jobs)) by exact (eq_trans KeepJobs Jobs).
  assert (Next : regs a R14 = add (regs stop RAX) size)
    by exact (f_equal (add (regs stop RAX)) (eq_trans KeepLen Len)).
  assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity).
  split.
  - intro Ended. rewrite Ended, Zero, Z.eqb_refl in Run.
    rewrite Ended in Next.
    replace (add (W 0) size) with size in Next by
      (unfold add; rewrite Zero, Z.add_0_l, W_U; reflexivity).
    exists (endCall b a). split.
    + exact (X64MainMoves.drive_more closeExecute 6 2 _ _ _ _ _ _ Run
        (end_call b a (skip (skip bits)) Code Free)).
    + exact (close_after_read f b sp jobs desc size ptr a Low Above Top Pos
        (eq_trans KeepFD FD) Next (eq_trans KeepPtr Ptr) Saved Loaded).
  - intro More.
    assert (Nonzero : U (regs stop RAX) <> 0).
    { intro Bad. apply More, U_injective. rewrite Bad. symmetry. exact Zero. }
    rewrite (proj2 (Z.eqb_neq _ _) Nonzero) in Run. exists a. split; [exact Run|].
    split.
    + split; [exact Next|]. split; [exact (eq_trans KeepPtr Ptr)|].
      split; [exact (caller_stack a sp Pos)|]. split; [exact Saved|]. exact (conj Loaded Free).
    + exact (conj (eq_trans KeepCap Cap) (conj (eq_trans KeepFD FD) eq_refl)).
Qed.

End X64MainReadEOF.
Print Assumptions X64MainReadEOF.read_result X64MainReadEOF.read_return.
