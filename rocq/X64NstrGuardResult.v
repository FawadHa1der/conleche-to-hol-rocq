(** Combine the source specialization and physical prologue on a single
    execution. In particular, the five guard ticks and the later return
    consume successive portions of the original stream. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64ExecutionBound X64NumericExecution X64MainMoves X64DriverNanonMiss
  X64DriverRomChild X64DriverRomBlock X64DriverRomStringCall
  X64InternalNstr X64DriverRomStringReturn X64NstrGuard X64DriverNstrGuard
  AguaLAbiLayout AguaLCheckerImage AguaCheckerTable.
Import X64Words X64 X64SetupStoreBytes X64TextImage X64ExecutionBound
  X64NumericExecution X64MainMoves X64DriverNanonMiss X64DriverRomChild
  X64DriverRomBlock X64DriverRomStringCall X64InternalNstr X64DriverRomStringReturn
  X64NstrGuard X64DriverNstrGuard AguaLAbiLayout AguaLCheckerImage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64NstrGuardResult.
Local Opaque checkerTable checkerText.

Definition AllocatedTrace b G input pins y :=
  forall bits, exists w r t v mid next n final rest,
    NumericStringCall b G input pins w r t y bits v mid /\
    drive numericExecute 5 v mid = Some (afterGuard b G v,next) /\
    drive numericExecute 245 y bits = Some (afterGuard b G v,next) /\
    GuardResult b G input pins v (afterGuard b G v) /\
    drive numericExecute n (afterGuard b G v) next = Some (final,rest) /\
    drive numericExecute (245 + n) y bits = Some (final,rest) /\
    NstrExit b G input pins v final /\ NstrResult b G input pins v final.

Lemma specialize_trace b G input pins y :
  GuardTrace b G input pins y -> AllocatedTrace b G input pins y.
Proof.
  intros Run bits.
  destruct (Run bits) as [w [r [t [v [mid [next [n [final [rest
    [Call [Head [Frame [Suffix [Whole Exit]]]]]]]]]]]]]].
  exists w,r,t,v,mid,next,n,final,rest.
  split; [exact Call|]. split; [exact Head|]. split.
  - exact (drive_more numericExecute 240 5 y bits v mid (afterGuard b G v) next
      (sc_drive _ _ _ _ _ _ _ _ _ _ _ Call) Head).
  - exact (conj Frame (conj Suffix (conj Whole (conj Exit
      (nstr_return_or_exhausted b G input pins v final Exit))))).
Qed.

Theorem mapped_nstr_allocation b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ThroughMiss b d G base size sp input pins (AllocatedTrace b G input pins).
Proof.
  intros Inputs Low High Bytes Separate G.
  pose proof (mapped_string_guard b d target base size ip pp sp input pins extra
    Inputs Low High Bytes Separate) as Before.
  eapply (map_miss b d G base size sp input pins); [|exact Before].
  intros w r t x y _ _ _ _ _ Previous.
  exact (specialize_trace b G input pins y Previous).
Qed.
End X64NstrGuardResult.
Print Assumptions X64NstrGuardResult.specialize_trace.
Print Assumptions X64NstrGuardResult.mapped_nstr_allocation.
