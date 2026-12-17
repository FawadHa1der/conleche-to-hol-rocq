(** The same input choice stream drives the guard, the residual intern_nstr
    computation and, on success, the return from rom_name to rom_names_to.
    Exhaustion retains its original machine state and remaining stream. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64CodeOverlay X64AbiMemRelHidden X64InternalImage X64ExecutionBound X64NumericExecution
  X64MainMoves X64DriverNanonMiss X64DriverRomChild X64DriverRomBlock
  X64DriverRomStringCall X64DriverRomStringExit X64InternalNstr X64RomStringCallBytes
  X64DriverRomStringReturn X64NstrPush X64NstrGuard X64DriverNstrGuard
  X64NstrGuardResult X64RomEqRun AguaLAbiLayout AguaLCheckerImage
  AguaLPhysicalLayout AguaLStatementPost AguaCheckerTable.
Import X64Words X64 X64SetupStoreBytes X64TextImage X64CodeOverlay X64AbiMemRelHidden
  X64InternalImage X64ExecutionBound X64NumericExecution X64MainMoves X64DriverNanonMiss
  X64DriverRomChild X64DriverRomBlock X64DriverRomStringCall X64DriverRomStringExit
  X64InternalNstr X64RomStringCallBytes X64DriverRomStringReturn X64NstrPush X64NstrGuard
  X64DriverNstrGuard X64NstrGuardResult X64RomEqRun AguaLAbiLayout AguaLCheckerImage
  AguaLPhysicalLayout AguaLStatementPost.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverRomEq.
Local Opaque checkerTable checkerText nstrPushed.

Definition EqTrace b G input pins y :=
  forall bits, exists w r t v mid next n final rest,
    NumericStringCall b G input pins w r t y bits v mid /\
    drive numericExecute 5 v mid = Some (afterGuard b G v,next) /\
    drive numericExecute 245 y bits = Some (afterGuard b G v,next) /\
    GuardResult b G input pins v (afterGuard b G v) /\
    drive numericExecute n (afterGuard b G v) next = Some (final,rest) /\
    drive numericExecute (245 + n) y bits = Some (final,rest) /\
    NstrExit b G input pins v final /\ NstrResult b G input pins v final /\
    ((GPost G (frameTop (machine v) 0) (machine v) (machine final) /\
      pc final = W (b + 1763538)) \/
     (pc final = returnPC b /\
      exists out remaining,
        drive numericExecute 11 final rest = Some (out,remaining) /\
        drive numericExecute (245 + n + 11) y bits = Some (out,remaining) /\
        RomEqResult b G (nstrPushed input pins) v out)).

Lemma continue_trace b G input pins y :
  LayoutOk G -> LayoutApart (checkerImage b) G ->
  0 <= b -> 2633170 + b < wordModulus ->
  AllocatedTrace b G input pins y -> EqTrace b G input pins y.
Proof.
  intros Layout Apart Low High Run bits.
  destruct (Run bits) as [w [r [t [v [mid [next [n [final [rest
    [Call [Head [Prefix [Guard [Suffix [Whole [Exit Result]]]]]]]]]]]]]]]].
  exists w,r,t,v,mid,next,n,final,rest.
  split; [exact Call|]. split; [exact Head|]. split; [exact Prefix|].
  split; [exact Guard|]. split; [exact Suffix|]. split; [exact Whole|].
  split; [exact Exit|]. split; [exact Result|].
  destruct Result as [Loaded [[PC [Post [Mem Value]]]|Exhausted]].
  - right. split; [exact PC|].
    destruct (return_to_names b G input pins (machine w) v final (nstrPushed input pins)
      Layout Apart Low High (sc_result _ _ _ _ _ _ _ _ _ _ _ Call)
      Loaded PC Post Mem Value rest) as [out [remaining [More EndState]]].
    exists out,remaining. split; [exact More|]. split; [|exact EndState].
    exact (drive_more numericExecute (245+n)%nat 11 y bits final rest out remaining Whole More).
  - left. exact Exhausted.
Qed.

Theorem mapped_eq_return b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ThroughMiss b d G base size sp input pins (EqTrace b G input pins).
Proof.
  intros Inputs Low High Bytes Separate G.
  pose proof (mapped_nstr_allocation b d target base size ip pp sp input pins extra
    Inputs Low High Bytes Separate) as Before.
  pose proof (reader_context Inputs) as Ctx.
  pose proof (reader_image_apart b d target base size ip pp sp input pins extra
    Inputs (text_apart _ _ _ _ _ _ _ _ _ Separate)) as Safe.
  eapply (map_miss b d G base size sp input pins); [|exact Before].
  intros w r t x y _ _ _ _ _ Previous.
  exact (continue_trace b G input pins y (ctx_layout _ _ _ _ _ _ _ _ _ Ctx)
    Safe Low High Previous).
Qed.
End X64DriverRomEq.
Print Assumptions X64DriverRomEq.continue_trace X64DriverRomEq.mapped_eq_return.
