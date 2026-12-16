(** A Linux PIE caller layout at the end of the huge-page advice loop.
    Six saved words follow the local frame. The mode, region length and
    region address inhabit three distinct stack slots. The original
    argument registers are arbitrary up to the live R14, R15 and RSP. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64SetupStoreBytes X64ELFMapping X64ELFRelocations X64ELFMainCall X64CallHoare
  X64OutputSteps X64OutputFrame X64CallerSelect X64CallerBytes
  AguaLGenLea AguaLStackFrames AguaLPhysicalLayout AguaLPhysicalMemory AguaLBufferCall AguaLELFMainCall AguaLELFTailImage.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64SetupStoreBytes X64ELFMapping X64ELFRelocations X64ELFMainCall X64CallHoare
  X64OutputSteps X64OutputFrame X64CallerSelect X64CallerBytes
  AguaLGenLea AguaLStackFrames AguaLPhysicalLayout AguaLPhysicalMemory AguaLBufferCall AguaLELFMainCall AguaLELFTailImage.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLELFCallerStack.

Definition savedWord v := map (fun i => byteAt i (U v)) (seq 0 8).
Definition savedWords (rs : registers) :=
  savedWord (rs RBX) ++ savedWord (rs R12) ++ savedWord (rs R13) ++
  savedWord (rs R14) ++ savedWord (rs R15) ++ savedWord (rs RBP).

Lemma saved_size rs : List.length (savedWords rs) = 48%nat.
Proof. reflexivity. Qed.

Definition localSP sp := address (sp+8).
Definition locals sp mode region length d :=
  let rsp := localSP sp in
  let m := store 8 (dmem d) rsp (U region) in
  let m := store 8 m (offset rsp 8) (U length) in
  setMem d (store 8 m (offset rsp 32) (U mode)).

Lemma local_values sp mode region length d :
  let m := dmem (locals sp mode region length d) in
  let rsp := localSP sp in
  load 8 m (offset rsp 0) = Some (U region) /\
  load 8 m (offset rsp 8) = Some (U length) /\
  load 8 m (offset rsp 32) = Some (U mode).
Proof.
  intros m rsp. unfold m, locals. cbn [setMem dmem]. fold rsp.
  assert (Far : DisjointWords (offset rsp 32) (offset rsp 0)).
  { apply (@array_words_disjoint rsp 4 0); unfold wordModulus; lia. }
  assert (Mid : DisjointWords (offset rsp 32) (offset rsp 8)).
  { apply (@array_words_disjoint rsp 4 1); unfold wordModulus; lia. }
  assert (Near : DisjointWords (offset rsp 8) (offset rsp 0)).
  { apply (@array_words_disjoint rsp 1 0); unfold wordModulus; lia. }
  split.
  - rewrite store_preserves_disjoint_word by exact Far.
    rewrite store_preserves_disjoint_word by exact Near.
    rewrite offset_zero. apply load_store_word.
  - split; [rewrite store_preserves_disjoint_word by exact Mid|]; apply load_store_word.
Qed.

Definition localFrame base size sp mode d :=
  locals sp mode (address base) (address size) d.
Definition withFrame base size sp mode rs d :=
  framed sp (savedWords rs) (localFrame base size sp mode d).
Definition caller f b value base size ip sp input mode rs d :=
  Data (fun r => match r with
      | R15 => address ip | R14 => address (List.length input) | RSP => localSP sp
      | _ => regs d r end)
    (status d)
    (install f b value (putBuffer ip input
      (blank base size sp (dmem (withFrame base size sp mode rs d)))))
    (zmms d).

Lemma caller_stack sp :
  localSP sp = add (address sp) (W 8).
Proof.
  unfold localSP,address. rewrite W_add_W. apply (f_equal W). lia.
Qed.

Lemma caller_window f text b value base size ip sp input mode rs d i :
  CheckerFile f text -> 2642696+b <= Z.of_nat base -> (base+size <= ip)%nat ->
  (ip + List.length input + 24 <= sp)%nat -> Z.of_nat (sp+384)<wordModulus ->
  (i <= 32)%nat ->
  let s := caller f b value base size ip sp input mode rs d in
  load 8 (dmem s) (offset (localSP sp) i) =
    load 8 (dmem (localFrame base size sp mode d)) (offset (localSP sp) i).
Proof.
  intros FileOK Image Region Input Top Range s.
  apply load_ext. intros j J.
  unfold localSP. rewrite !address_offset.
  change (dmem (prior f b value base size ip sp input (withFrame base size sp mode rs d))
    (address (sp+8+i+j)) =
    dmem (localFrame base size sp mode d) (address (sp+8+i+j))).
  rewrite (external_byte f text b value base size ip sp input
    (withFrame base size sp mode rs d) _ FileOK) by lia.
  rewrite buffer_outside by lia. unfold blank. rewrite address_value by lia.
  rewrite Nat2Z.id. cbv zeta.
  rewrite (proj2 (Nat.ltb_ge (sp+8+i+j) (base+size)) ltac:(lia)),
    (proj2 (Nat.ltb_ge (sp+8+i+j) (sp+8)) ltac:(lia)).
  rewrite !Bool.andb_false_r. cbn [orb dmem withFrame framed setMem].
  apply buffer_outside; lia.
Qed.

Lemma mapped_image f text b value old :
  CheckerFile f text -> 0 <= b -> 2642696+b < wordModulus ->
  ImageAt f b (install f b value old).
Proof.
  intros FileOK Low High a p Range.
  rewrite (installed _ _ _ _ _ _ FileOK), site_value by (unfold Offsets in Range; lia).
  replace (a+b-b) with a by lia. rewrite relocate_outside.
  - destruct Range as [[Ro ->]|[Ex ->]].
    + apply read_only_mapping. lia.
    + apply executable_mapping. lia.
  - intros slot Member. pose proof (checker_relocations slot Member). unfold Offsets in Range. lia.
Qed.

Theorem caller_facts f text b value base size ip sp input mode rs d :
  CheckerFile f text -> 0 <= b -> 2642696+b <= Z.of_nat base -> (base+size <= ip)%nat ->
  (ip + List.length input + 24 <= sp)%nat -> Z.of_nat (sp+384)<wordModulus ->
  let s := caller f b value base size ip sp input mode rs d in
  ImageAt f b (dmem s) /\
  Slot s 32 mode /\ Slot s 0 (address base) /\ Slot s 8 (address size) /\
  (exists old, load 8 (dmem s) (callSP s) = Some old).
Proof.
  intros FileOK Low Image Region Input Top s.
  pose proof (caller_window f text b value base size ip sp input mode rs d) as Read.
  destruct (local_values sp mode (address base) (address size) d) as [Base [Size Mode]].
  split.
  - unfold s, caller. cbn [dmem]. apply (mapped_image f text b value _ FileOK Low). lia.
  - split; [exact (eq_trans (Read 32%nat FileOK Image Region Input Top ltac:(lia)) Mode)|].
    split; [exact (eq_trans (Read 0%nat FileOK Image Region Input Top ltac:(lia)) Base)|].
    split; [exact (eq_trans (Read 8%nat FileOK Image Region Input Top ltac:(lia)) Size)|].
    assert (SP : callSP s = address sp).
    { change (sub (localSP sp) (W 8) = address sp). rewrite caller_stack. apply add_sub_restore. }
    rewrite SP. apply load_owned. intros j J. rewrite address_offset.
    exists (B 0).
    change (dmem (prior f b value base size ip sp input (withFrame base size sp mode rs d))
      (address (sp+j)) = Some (B 0)).
    rewrite (external_byte f text b value base size ip sp input
      (withFrame base size sp mode rs d) _ FileOK) by lia.
    rewrite buffer_outside by lia. apply blank_byte; lia.
Qed.

End AguaLELFCallerStack.
Print Assumptions AguaLELFCallerStack.caller_facts.
