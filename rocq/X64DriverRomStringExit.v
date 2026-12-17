(** Reuse the first reader CALL and the same remaining choice bits
    through the compiled interner. Its execution length can depend on
    those bits. The caller's 240 steps are counted exactly once. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64MainMoves X64SetupStoreBytes X64CheckModeFrame X64CodeOverlay X64AbiOverlay
  X64TextImage X64CheckerSetup X64AbiMemRelHidden X64InternalImage X64InternalNstr
  X64DriverNanonMiss X64DriverRomChild X64DriverRomBlock X64DriverRomScan
  X64DriverRomStringCall AguaLAbiLayout AguaLAbiCall AguaLPhysicalLayout
  AguaLDriverFirstState AguaLCheckerImage AguaCheckerTable AguaCheckerAbi.
Import X64Words X64 X64ExecutionBound X64NumericExecution X64MainMoves
  X64SetupStoreBytes X64CheckModeFrame X64CodeOverlay X64AbiOverlay X64TextImage
  X64CheckerSetup X64AbiMemRelHidden X64InternalImage X64InternalNstr
  X64DriverNanonMiss X64DriverRomChild X64DriverRomBlock X64DriverRomScan
  X64DriverRomStringCall AguaLAbiLayout AguaLAbiCall AguaLPhysicalLayout
  AguaLDriverFirstState AguaLCheckerImage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverRomStringExit.
Local Opaque checkerText checkerTable abiNeed drvNeed.

Lemma reader_image_apart b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  AbiImageApart (checkerImage b) base size ip (List.length input) pp (List.length pins) sp ->
  LayoutApart (checkerImage b)
    (abiLayout checkerTable base ip (List.length input) pp (List.length pins)).
Proof.
  intros [Call [Need _]] Apart.
  rewrite <- checker_entry_size in Need. apply Nat2Z.inj_le in Need.
  rewrite driver_need_definition in Need.
  assert (Small : (abiNeed checkerTable <= size)%nat) by lia.
  exact (abi_layout_apart (checkerImage b) checkerTable base size ip _ pp _ sp
    checker_abi_table_valid (abi_call_geometry checkerTable _ _ _ _ _ _ _ _ _ Call Small)
    Apart).
Qed.

Lemma entry_image image base size ip ni pp np sp d v :
  LoadedImage image (dmem d) -> AbiImageApart image base size ip ni pp np sp ->
  (forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q) ->
  LoadedImage image (dmem (machine v)).
Proof.
  intros Loaded Apart Keep q z Byte.
  rewrite (Keep q (abi_image_outside image base size ip ni pp np sp q z Apart Byte)).
  exact (Loaded q z Byte).
Qed.

Definition CanRunNstr b G input pins v :=
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps v bits = Some (final,rest) /\
    NstrExit b G input pins v final.

Theorem mapped_string_body b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ThroughBlock b d G base size sp input pins (NumericStringCall b G input pins)
    (CanRunNstr b G input pins).
Proof.
  intros Inputs Low High Bytes Separate G.
  pose proof (reader_context Inputs) as Ctx.
  pose proof (text_apart _ _ _ _ _ _ _ _ _ Separate) as Apart.
  pose proof (reader_image_apart b d target base size ip pp sp input pins extra
    Inputs Apart) as Safe.
  pose proof (text_loaded _ _ _ Bytes) as Loaded.
  refine (mapped_string_call b d target base size ip pp sp input pins extra
    Inputs Low High Bytes Separate (CanRunNstr b G input pins) _).
  intros w r t y bits v mid Call Keep.
  exact (run_nstr b G input pins (machine w) v Low High
    (ctx_layout _ _ _ _ _ _ _ _ _ Ctx) (ctx_table _ _ _ _ _ _ _ _ _ Ctx)
    (entry_image (checkerImage b) base size ip _ pp _ sp d v Loaded Apart Keep)
    Safe (sc_result _ _ _ _ _ _ _ _ _ _ _ Call)).
Qed.

Definition NstrTrace b G input pins y :=
  forall bits, exists w r t v mid steps final rest,
    NumericStringCall b G input pins w r t y bits v mid /\
    drive numericExecute steps v mid = Some (final,rest) /\
    drive numericExecute (240 + steps) y bits = Some (final,rest) /\
    NstrExit b G input pins v final.

Theorem mapped_string_exit b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ThroughMiss b d G base size sp input pins (NstrTrace b G input pins).
Proof.
  intros Inputs Low High Bytes Separate G.
  pose proof (mapped_string_body b d target base size ip pp sp input pins extra
    Inputs Low High Bytes Separate) as Prefix.
  unfold ThroughBlock in Prefix.
  eapply (map_miss b d G base size sp input pins); [|exact Prefix].
  intros w0 r0 t0 x y _ _ _ _ _ Before bits.
  destruct (Before bits) as [w [r [t [v [mid [Call [_ [bound Body]]]]]]]].
  destruct (Body mid) as [steps [final [rest [_ [Drive Exit]]]]].
  exists w,r,t,v,mid,steps,final,rest. split; [exact Call|]. split; [exact Drive|].
  split; [|exact Exit].
  exact (drive_more numericExecute 240 steps y bits v mid final rest
    (sc_drive _ _ _ _ _ _ _ _ _ _ _ Call) Drive).
Qed.
End X64DriverRomStringExit.
Print Assumptions X64DriverRomStringExit.reader_image_apart.
Print Assumptions X64DriverRomStringExit.mapped_string_body.
Print Assumptions X64DriverRomStringExit.mapped_string_exit.
