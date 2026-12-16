(** The two branches use the same file arguments, but the phase A arm
    also copies the region base and length to callee-save registers.
    The incoming argument registers themselves are unrestricted. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64MainMoves X64CallHoare
  X64ELFMainCall X64OutputExecution X64OutputSteps X64OutputPaths
  X64CallerExecution X64CallerBytes X64CallerSelect.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64MainMoves X64CallHoare
  X64ELFMainCall X64OutputExecution X64OutputSteps X64OutputPaths
  X64CallerExecution X64CallerBytes X64CallerSelect.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CallerArguments.

Definition copied d :=
  setReg (setReg d RDI (regs d R15)) RSI (regs d R14).
Definition serialArgs d region length :=
  setReg (setReg (copied d) R8 region) R9 length.
Definition phaseAArgs d region length :=
  setReg (setReg (setReg (setReg (copied d) R12 region) R8 region)
    RBX length) R9 length.
Definition beforeSerial b d mode region length :=
  serialArgs (selectedMode b d mode) region length.
Definition beforePhaseA b d mode region length :=
  phaseAArgs (selectedMode b d mode) region length.

Record CallerArgs b d mode region length next : Prop := {
  arg_input : regs next RDI = regs d R15;
  arg_input_length : regs next RSI = regs d R14;
  arg_pins : regs next RDX = site b 12400;
  arg_pin_length : regs next RCX = W 1441908;
  arg_region : regs next R8 = region;
  arg_region_length : regs next R9 = length;
  arg_mode : regs next R13 = mode;
  arg_stack : regs next RSP = regs d RSP;
  arg_memory : dmem next = dmem d
}.

Lemma input_args b p q k d bits :
  p + 3 = q -> q + 3 = k ->
  BytesAt (dmem d) (site b p) copyInput ->
  BytesAt (dmem d) (site b q) copyLength ->
  drive outputExecute 2 (State d (site b p)) bits = Some (State (copied d) (site b k),bits).
Proof.
  intros P Q A B.
  set (a := setReg d RDI (regs d R15)).
  pose proof (move64 b p q d bits copyInput RDI R15 P
    ltac:(intro; reflexivity) A ltac:(cbn [copyInput List.length]; lia)) as First.
  pose proof (move64 b q k a bits copyLength RSI R14 Q
    ltac:(intro; reflexivity) B ltac:(cbn [copyLength List.length]; lia)) as Last.
  unfold Step in First,Last. cbn [drive]. rewrite First. fold a. rewrite Last. reflexivity.
Qed.

Lemma serial_moves b d region length bits :
  SerialAt (dmem d) b -> Slot d 0 region -> Slot d 8 length ->
  drive outputExecute 4 (State d (site b 1499029)) bits =
    Some (State (serialArgs d region length) (callPC b),bits).
Proof.
  intros Code Base Size.
  pose proof (input_args b 1499029 1499032 1499035 d bits eq_refl eq_refl
    (subbytes _ b 1499029 serialText 0 copyInput eq_refl Code)
    (subbytes _ b 1499029 serialText 3 copyLength eq_refl Code)) as Copy.
  set (a := copied d). set (r := setReg a R8 region).
  pose proof (load_slot b 1499035 1499039 a bits readBase 4 R8 0 region
    ltac:(cbn [readBase List.length]; lia) eq_refl ltac:(intro; reflexivity) Base
    (subbytes _ b 1499029 serialText 6 readBase eq_refl Code)) as Start.
  pose proof (load_slot b 1499039 1499044 r bits readLength 5 R9 8 length
    ltac:(cbn [readLength List.length]; lia) eq_refl ltac:(intro; reflexivity) Size
    (subbytes _ b 1499029 serialText 10 readLength eq_refl Code)) as EndAt.
  refine (drive_more outputExecute 2 2 _ _ _ _ _ _ Copy _).
  unfold Step in Start,EndAt. cbn [drive]. fold a. rewrite Start. fold r. rewrite EndAt. reflexivity.
Qed.

Theorem to_serial b d mode region length bits :
  SelectAt (dmem d) b -> SerialAt (dmem d) b ->
  Slot d 32 mode -> Slot d 0 region -> Slot d 8 length ->
  jobs mode < 2 ->
  let next := beforeSerial b d mode region length in
  drive callerExecute 9 (State d (site b 1498871)) bits =
    Some (State next (callPC b),bits) /\
  CallerArgs b d mode region length next.
Proof.
  intros Select Code Mode Base Size Few next.
  pose proof (choose_checker b d bits mode Select Mode) as Start.
  unfold sequential in Start. rewrite (proj2 (Z.ltb_lt _ _) Few) in Start.
  pose proof (serial_moves b (selectedMode b d mode) region length bits Code Base Size) as Moves.
  split.
  - exact (drive_more _ _ _ _ _ _ _ _ _ Start (lift_output _ _ _ _ Moves)).
  - constructor; reflexivity.
Qed.

Lemma phase_a_moves b d region length bits :
  PhaseAAt (dmem d) b -> Slot d 0 region -> Slot d 8 length ->
  drive outputExecute 6 (State d (site b 1498898)) bits =
    Some (State (phaseAArgs d region length) (site b 1498919),bits).
Proof.
  intros Code Base Size.
  pose proof (input_args b 1498898 1498901 1498904 d bits eq_refl eq_refl
    (subbytes _ b 1498898 phaseAText 0 copyInput eq_refl Code)
    (subbytes _ b 1498898 phaseAText 3 copyLength eq_refl Code)) as Copy.
  set (a := copied d). set (r := setReg a R12 region).
  set (v := setReg r R8 (regs r R12)). set (l := setReg v RBX length).
  pose proof (load_slot b 1498904 1498908 a bits readBase12 4 R12 0 region
    ltac:(cbn [readBase12 List.length]; lia) eq_refl ltac:(intro; reflexivity) Base
    (subbytes _ b 1498898 phaseAText 6 readBase12 eq_refl Code)) as First.
  pose proof (move64 b 1498908 1498911 r bits copyBase12 R8 R12 eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498898 phaseAText 10 copyBase12 eq_refl Code)
    ltac:(cbn [copyBase12 List.length]; lia)) as Second.
  pose proof (load_slot b 1498911 1498916 v bits readLengthBX 5 RBX 8 length
    ltac:(cbn [readLengthBX List.length]; lia) eq_refl ltac:(intro; reflexivity) Size
    (subbytes _ b 1498898 phaseAText 13 readLengthBX eq_refl Code)) as Third.
  pose proof (move64 b 1498916 1498919 l bits copyLengthBX R9 RBX eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498898 phaseAText 18 copyLengthBX eq_refl Code)
    ltac:(cbn [copyLengthBX List.length]; lia)) as Last.
  refine (drive_more outputExecute 2 4 _ _ _ _ _ _ Copy _).
  unfold Step in First,Second,Third,Last. cbn [drive]. fold a.
  rewrite First. fold r. rewrite Second. fold v. rewrite Third. fold l. rewrite Last. reflexivity.
Qed.

Theorem to_phase_a b d mode region length bits :
  SelectAt (dmem d) b -> PhaseAAt (dmem d) b ->
  Slot d 32 mode -> Slot d 0 region -> Slot d 8 length ->
  2 <= jobs mode -> (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  let next := beforePhaseA b d mode region length in
  let entry := callState next (site b 1498924) in
  drive callerExecute 12 (State d (site b 1498871)) bits =
    Some (State entry (site b 1500476),bits) /\
  CallerArgs b d mode region length next /\
  regs entry R12 = region /\ regs entry RBX = length /\
  load 8 (dmem entry) (regs entry RSP) = Some (U (site b 1498924)).
Proof.
  intros Select Code Mode Base Size Many SlotOK next entry.
  pose proof (choose_checker b d bits mode Select Mode) as Start.
  unfold sequential in Start. rewrite (proj2 (Z.ltb_ge _ _) Many) in Start.
  pose proof (phase_a_moves b (selectedMode b d mode) region length bits Code Base Size) as Moves.
  pose proof (direct_call b 1498919 1498924 1500476 1552 next bits
    [B 16; B 6; B 0; B 0] eq_refl eq_refl eq_refl eq_refl SlotOK
    (subbytes _ b 1498898 phaseAText 21 phaseACall eq_refl Code)) as Call.
  assert (ToEntry : drive outputExecute 1 (State next (site b 1498919)) bits =
    Some (State entry (site b 1500476),bits)).
  { unfold Step in Call. cbn [drive]. rewrite Call. reflexivity. }
  split.
  - pose proof (drive_more _ _ _ _ _ _ _ _ _ Moves ToEntry) as Run.
    exact (drive_more _ _ _ _ _ _ _ _ _ Start (lift_output _ _ _ _ Run)).
  - split; [constructor; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    exact (call_return_word next (site b 1498924)).
Qed.

End X64CallerArguments.
Print Assumptions X64CallerArguments.to_serial X64CallerArguments.to_phase_a.
