(** The same source and image premises now recover the traversal's
    saved cursor, count, vector index and return word on success. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64InternNanonBytes X64InternNanonHead X64DriverNanonMiss X64DriverRomChild
  X64DriverRomBlock X64DriverRomStringCall X64RomEqRun X64DriverRomEq
  X64RomEqOrigin X64RomEqCaller AguaLAbiLayout AguaLCheckerImage
  AguaLPhysicalLayout AguaCheckerTable.
Import X64Words X64 X64SetupStoreBytes X64TextImage X64InternNanonBytes
  X64InternNanonHead X64DriverNanonMiss X64DriverRomChild X64DriverRomBlock
  X64DriverRomStringCall X64RomEqRun X64DriverRomEq X64RomEqOrigin X64RomEqCaller
  AguaLAbiLayout AguaLCheckerImage AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverRomEqSlots.
Local Opaque checkerText checkerTable.

Definition EqSlotsTrace b G input pins y :=
  EqTrace b G input pins y /\
  forall w r t bits v mid m out,
    NumericStringCall b G input pins w r t y bits v mid ->
    RomEqResult b G m v out -> ReturnedSlots b G (machine out).

Theorem mapped_eq_slots b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ThroughMiss b d G base size sp input pins (EqSlotsTrace b G input pins).
Proof.
  intros Inputs Low High Bytes Separate G.
  pose proof (mapped_eq_return b d target base size ip pp sp input pins extra
    Inputs Low High Bytes Separate) as Trace.
  pose proof (reader_context Inputs) as Ctx.
  pose proof (ctx_layout _ _ _ _ _ _ _ _ _ Ctx) as Layout.
  pose proof (ctx_table _ _ _ _ _ _ _ _ _ Ctx) as Table.
  assert (Fits : InternNanonFits b) by (unfold InternNanonFits; lia).
  assert (Off : InternNanonOffStack b G).
  { unfold ReaderInputs in Inputs.
    destruct Inputs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Place & _).
    intros i I. exact (ctx_off _ _ _ _ _ _ _ _ _ Ctx _ (Place i I)). }
  eapply (map_miss b d G base size sp input pins);
    [|exact (keep_origins b d G base size sp input pins (EqTrace b G input pins) Trace)].
  intros w0 r0 t0 x y _ _ _ _ _ [Origin Run].
  split; [exact Run|]. intros w r t bits v mid m out Call Result.
  pose proof (suffix_slots b G input pins w r t y bits v mid Layout Table Fits Off Origin Call)
    as Outer.
  exact (return_slots b G input pins (machine w) v m out Layout Table Outer
    (sc_result _ _ _ _ _ _ _ _ _ _ _ Call) Result).
Qed.
End X64DriverRomEqSlots.
Print Assumptions X64DriverRomEqSlots.mapped_eq_slots.
