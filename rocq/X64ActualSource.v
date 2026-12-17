(** A single dispatch consumes one unit below abiFuelM. Inlining
    contributes the other unit up to abiFuel. This gives an exact
    equality at checkerDriverFirst for every non-resource exit,
    including all non-fuel errors. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CodeOverlay X64InternalImage X64InternalExit
  X64CheckerCallBytes X64RomPairRun X64PinObservation X64FrontRejectSource
  X64DriverCheckAReturn X64CheckAFuel X64ActualCheckA
  AguaLModeDispatch AguaLCheckModeThree AguaLCheckModeProgram
  AguaLCheckLoadedCapacity AguaLInlineRun AguaLRunFuelRef AguaLAbiLayout
  AguaLStatementPost AguaLStatementContract AguaLPhysicalLayout AguaLPhysicalMemory
  AguaL AguaCheckerInlinedProgram AguaCheckerSourceProgram AguaCheckerInlineProgram
  AguaCheckerCallExecution AguaCheckerCompleteDriverExecution.
Import ListNotations X64Words X64 X64CodeOverlay X64InternalImage X64InternalExit
  X64CheckerCallBytes X64RomPairRun X64PinObservation X64FrontRejectSource
  X64DriverCheckAReturn X64CheckAFuel X64ActualCheckA
  AguaLModeDispatch AguaLCheckModeThree AguaLCheckModeProgram
  AguaLCheckLoadedCapacity AguaLInlineRun AguaLRunFuelRef AguaLAbiLayout
  AguaLStatementPost AguaLStatementContract AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ActualSource.
Local Opaque Nat.pow abiFuelM abiFuel innerFuel AguaL.run
  AguaCheckerInlinedProgram AguaCheckerSourceProgram.

Lemma check_body input pins :
  AguaL.run AguaCheckerInlinedProgram abiFuelM "check" [] (loaded input pins) =
  AguaL.mapResult firstResult (checkedBody input pins).
Proof.
  rewrite <- inner_succ.
  exact (run_select_check_a (loaded input pins) (W 0) innerFuel
    (generated_check_mode_three (loaded input pins) eq_refl)).
Qed.

Lemma body_refs input pins :
  let answer := AguaL.mapResult firstResult (checkedBody input pins) in
  RunRef (checkerDriverFirst input pins) answer /\
  RunRef (checkOriginal input pins) answer /\
  RunRef (checkResult input pins secondDepth) answer.
Proof.
  cbv zeta. rewrite <- check_body.
  pose proof (checker_inlined_run_ref abiFuelM "check" [] (loaded input pins)) as One.
  rewrite checker_source_fuel in One.
  split; [exact One|]. split.
  - exact (@run_ref_trans _ _ _ _ (source_ref input pins) One).
  - unfold checkResult. apply AguaLRunFuelRef.run_more. unfold secondDepth. lia.
Qed.

Local Opaque checkedBody checkOriginal checkResult checkerDriverFirst.
Lemma body_ok input pins vs m :
  checkedBody input pins = AguaL.Ok (vs,m) ->
  let out := AguaL.Ok ([hd (W 0) vs],m) in
  checkerDriverFirst input pins = out /\
  checkOriginal input pins = out /\
  checkResult input pins secondDepth = out.
Proof.
  intro Run. pose proof (body_refs input pins) as Refs.
  cbv zeta in Refs. rewrite Run in Refs. exact Refs.
Qed.
Lemma body_error input pins err :
  err <> AguaL.OutOfFuel -> checkedBody input pins = AguaL.Error err ->
  checkerDriverFirst input pins = AguaL.Error err /\
  checkOriginal input pins = AguaL.Error err /\
  checkResult input pins secondDepth = AguaL.Error err.
Proof.
  intros Used Run. pose proof (body_refs input pins) as Refs.
  cbv zeta in Refs. rewrite Run in Refs.
  destruct err; [contradiction|exact Refs|exact Refs|exact Refs].
Qed.

Record ValueExit b G input pins m s : Prop := {
  ve_pc : pc s = afterCall b;
  ve_base : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  ve_heap : MemRel G m (dmem (machine s));
  ve_image : LoadedImage (checkerImage b) (dmem (machine s));
  ve_first : checkerDriverFirst input pins = AguaL.Ok ([regs (machine s) RAX],m);
  ve_both : SameResult input pins s m
}.

Definition Classified b G input pins s :=
  (exists m, ValueExit b G input pins m s) \/
  (Stopped b input pins s /\
    (pc s = exhaustedPC b \/ checkerDriverFirst input pins = checkOriginal input pins)).

Theorem body_class b G input pins a s :
  U (regs (machine a) R15) = Z.of_nat (tableAddress G) ->
  BodyExit b G input pins a s -> Classified b G input pins s.
Proof.
  intros Base [Image [[PC [Post (vs & m & Run & Heap & Out)]]|
    [_ [[PC (e & Run & Plain)]|[[PC Run]|Exhausted]]]]].
  - left. exists m.
    pose proof (check_result_rax G vs (machine s) Out) as Word.
    destruct (body_ok input pins vs m Run) as [First [Original Checked]].
    constructor.
    + exact PC.
    + rewrite (tp_table Post). exact Base.
    + exact Heap.
    + exact Image.
    + rewrite Word. exact First.
    + unfold SameResult. rewrite Word. exact (conj Checked Original).
  - right. destruct (body_error input pins e (proj1 Plain) Run) as [First [Original Checked]].
    split.
    + right. exists e. exact (conj (proj1 Plain)
        (conj (or_introl (conj PC Plain)) (conj Checked Original))).
    + right. exact (eq_trans First (eq_sym Original)).
  - right. set (e := AguaL.Aborted (regs (machine s) RBX)).
    assert (Live : e <> AguaL.OutOfFuel) by discriminate.
    destruct (body_error input pins e Live Run) as [First [Original Checked]].
    split.
    + right. exists e. exact (conj Live
        (conj (or_intror (conj PC eq_refl)) (conj Checked Original))).
    + right. exact (eq_trans First (eq_sym Original)).
  - right. exact (conj (or_introl Exhausted) (or_introl Exhausted)).
Qed.
End X64ActualSource.
