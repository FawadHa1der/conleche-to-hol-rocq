(** Normalize the actual suffix of check_a. The two normal returns
    have one interface. Either a frontend rejection returned 1, or
    compaction returned and the final control word was added modulo
    2^64. This distinction does not assume any bound on that word.
    Native exhaustion is kept separate from source errors. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CodeOverlay X64InternalImage
  X64ExecutionBound X64NumericExecution X64CheckerCallBytes X64InternCallBytes
  X64PinObservation X64RomPairFrame X64RomPairRun X64DriverRomBlock X64DriverRomLs
  X64ReservedCall X64ReservedTrace X64CheckAReturned X64FrontCallFrame X64DriverFrontPair
  X64FrontDecisionSteps X64FrontDecisionFrame X64FrontRejectSource X64DriverFrontDecision
  X64DriverFrontReturned X64DriverAllPins X64DriverInstallFold X64InstallFoldSource
  X64DriverParCompact X64CheckAResultSteps X64DriverCheckAReturn
  AguaL AguaLAbiLayout AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementContract
  AguaLCheckLoadedPresize AguaLCheckLoadedNames AguaLCheckLoadedFront
  AguaCheckerInlinedData AguaCheckerTable.
Import ListNotations X64Words X64 X64CodeOverlay X64InternalImage
  X64ExecutionBound X64NumericExecution X64CheckerCallBytes X64InternCallBytes
  X64PinObservation X64RomPairFrame X64RomPairRun X64DriverRomBlock X64DriverRomLs
  X64ReservedCall X64ReservedTrace X64FrontCallFrame X64DriverFrontPair
  X64FrontDecisionSteps X64FrontDecisionFrame X64FrontRejectSource X64DriverFrontDecision
  X64DriverFrontReturned X64DriverAllPins X64DriverInstallFold X64InstallFoldSource
  X64DriverParCompact X64CheckAResultSteps X64DriverCheckAReturn
  AguaLAbiLayout AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementContract
  AguaLCheckLoadedPresize AguaLCheckLoadedNames AguaLCheckLoadedFront.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverCheckAComplete.
Local Opaque drive numericExecute checkerImage checkOriginal checkResult secondDepth
  checkerTable AguaCheckerInlinedData0001 AguaL.run.

Record Normal b G input pins m final : Prop := {
  nr_pc : pc final = afterCall b;
  nr_space : Distance G (machine final) = 1073741824;
  nr_table : U (regs (machine final) R15) = Z.of_nat (tableAddress G);
  nr_fuel : U (regs (machine final) R14) <= 4611686018427366514;
  nr_memory : MemRel G m (dmem (machine final));
  nr_image : LoadedImage (checkerImage b) (dmem (machine final));
  nr_source : SameResult input pins final m;
  nr_reason : (exists d, frontPass d = false /\ Rejected b G m d final) \/
              (exists d x, Accepted b G m d final x)
}.

Definition Outcome b G input pins y bits :=
  exists n final tail, drive numericExecute n y bits = Some (final,tail) /\
    (Stopped b input pins final \/ exists m, Normal b G input pins m final).

Lemma compact_outcome b G input pins extra y bits prefix u rest m :
  Setup b G -> Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  CompactTrace b G input pins y bits prefix u rest m ->
  Outcome b G input pins y bits.
Proof.
  intros SetupOk Fit Prefix (ticks & s & last & _ & Whole & Branch).
  destruct Branch as [[_ [_ [_ [Fuel _]]]]|[_ [_ More]]].
  - exists (prefix+ticks)%nat,s,last. split; [exact Whole|]. left. left. exact Fuel.
  - destruct More as (limit & steps & final & tail & _ & _ & _ & _ & Total & _ & Cases).
    destruct Cases as [Stop|(vs & t & _ & Ready)].
    + exists (prefix+ticks+steps)%nat,final,tail. split; [exact Total|]. left.
      exact (checked_compact_halt b G input pins extra u m s final Fit Prefix Stop).
    + destruct (checked_return b G input pins extra y bits (prefix+ticks+steps)%nat final tail t
        SetupOk Fit Prefix Total Ready) as (x & v & remain & _ & Done & Result & Fuel & Source).
      exists (prefix+ticks+steps+7)%nat,v,remain. split; [exact Done|].
      right. exists t. constructor.
      * exact (ac_pc _ _ _ _ _ _ Result).
      * exact (ac_space _ _ _ _ _ _ Result).
      * exact (ac_table _ _ _ _ _ _ Result).
      * exact Fuel.
      * exact (ac_memory _ _ _ _ _ _ Result).
      * exact (ac_image _ _ _ _ _ _ Result).
      * exact Source.
      * right. exists (machine final),x. exact Result.
Qed.

Lemma fold_outcome b G input pins extra y bits u m :
  Setup b G -> Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  AfterFold b G input pins y bits u m ->
  Outcome b G input pins y bits.
Proof.
  intros SetupOk Fit Prefix (n & v & rest & Prior & Cases).
  destruct Cases as [[_ [_ [Fuel _]]]|(s & _ & _ & Branch)].
  - exists n,v,rest. split; [exact Prior|]. left. left. exact Fuel.
  - destruct Branch as [Stop|(vs & t & _ & _ & Trace)].
    + exists n,v,rest. split; [exact Prior|]. left.
      exact (checked_fold_halt b G input pins extra u m s v Fit Prefix Stop).
    + exact (compact_outcome b G input pins extra y bits n v rest t SetupOk Fit Prefix Trace).
Qed.

Lemma front_outcome b G input pins extra y bits :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  FrontEndStop b G input pins y bits -> Outcome b G input pins y bits.
Proof.
  intros Fit Prefix (n & final & tail & Trace & Stops).
  exists n,final,tail. split; [exact Trace|]. left.
  destruct Stops as [(m & d & _ & _ & Fuel & _)|(f & m & s & Stop)].
  - left. exact Fuel.
  - exact (checked_front_halt b G input pins extra f m s final Fit Prefix Stop).
Qed.

Theorem observed_return b base ip ni pp np input pins extra y bits h :
  let G := abiLayout checkerTable base ip ni pp np in
  Setup b G -> Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  Observed b G input pins y bits h -> Outcome b G input pins y bits.
Proof.
  intros G SetupOk Fit Prefix View.
  destruct View as [Stop|(a & t & prefix & u & rest & m & _ & Caller & _ & _ & Decision)].
  - exact (front_outcome b G input pins extra y bits Fit Prefix Stop).
  - destruct Decision as (ticks & s & last & _ & Whole & Cases).
    destruct Cases as [[Fail [_ [Reject [PC Answer]]]]|[_ [_ Branch]]].
    + exists (prefix+ticks)%nat,s,last. split; [exact Whole|]. right. exists m.
      constructor.
      * exact PC.
      * exact (rej_space _ _ _ _ _ Reject).
      * exact (rej_table _ _ _ _ _ Reject).
      * rewrite (rej_fuel _ _ _ _ _ Reject). exact (fc_fuel _ _ _ _ _ Caller).
      * exact (rej_memory _ _ _ _ _ Reject).
      * exact (rej_image _ _ _ _ _ Reject).
      * unfold SameResult. rewrite (rej_rax _ _ _ _ _ Reject).
        exact (rejected_program input pins extra u m Fit Prefix Answer).
      * left. exists (machine u). exact (conj Fail Reject).
    + destruct Branch as [[_ [_ [_ [Fuel _]]]]|[_ [_ Prep]]].
      * exists (prefix+ticks)%nat,s,last. split; [exact Whole|]. left. left. exact Fuel.
      * pose proof (after_prepare b G input pins y bits h a t u m (prefix+ticks)%nat s last
          SetupOk Prep) as Pins.
        destruct (abi_compact b base ip ni pp np input pins y bits SetupOk Pins)
          as [Stop|(n & v & tail & r & w & remain & _ & _ & _ & _ & _ & _ & Fold)].
        -- exact (front_outcome b G input pins extra y bits Fit Prefix Stop).
        -- exact (fold_outcome b G input pins extra y bits w r SetupOk Fit Prefix Fold).
Qed.

Lemma reserved_error input pins extra (initial : state) e :
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra -> e <> AguaL.OutOfFuel ->
  fullCall input pins = AguaL.Error e ->
  checkResult input pins secondDepth = AguaL.Error e /\ checkOriginal input pins = AguaL.Error e.
Proof.
  intros Fit Prefix NotFuel Error.
  refine (checked_error input pins extra initial e Fit Prefix NotFuel _).
  intros start _. rewrite walk_frontend.
  change (onResult (fullCall input pins)
    (afterReservedValue (Datatypes.S secondDepth) (internEntry input pins start)) = AguaL.Error e).
  rewrite Error. reflexivity.
Qed.

Theorem reader_return b d target base size ip pp sp input pins extra y bits ls zero n u rest m :
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReaderInputs b d target base size ip pp sp input pins extra -> Setup b G ->
  X64CheckAReturned.Returned b G input pins y bits (afterInternCall b) ls zero n u rest m ->
  Outcome b G input pins y bits.
Proof.
  intros G Inputs SetupOk Trace. unfold ReaderInputs in Inputs.
  destruct Inputs as (_ & _ & _ & Length & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Prefix & _).
  assert (Fit : Z.of_nat (List.length pins) < wordModulus).
  { unfold halfModulus in Length. unfold wordModulus. lia. }
  destruct (observe_returned b G input pins y bits ls zero n u rest m SetupOk Trace)
    as (ticks & v & last & _ & Total & Cases).
  destruct Cases as [[_ [Guard Error]]|[_ [_ [_ [_ [_ View]]]]]].
  - exists (n+ticks)%nat,v,last. split; [exact Total|]. left. right.
    exists (AguaL.Aborted (W 0)). split; [discriminate|]. split.
    + left. destruct Guard as [_ [_ [PC _]]]. split; [exact PC|].
      exact (proj2 (plain_abort (W 0)) eq_refl).
    + exact (reserved_error input pins extra u (AguaL.Aborted (W 0)) Fit Prefix ltac:(discriminate) Error).
  - exact (observed_return b base ip (List.length input) pp (List.length pins)
      input pins extra y bits _ SetupOk Fit Prefix View).
Qed.
End X64DriverCheckAComplete.
