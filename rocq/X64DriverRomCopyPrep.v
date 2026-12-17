(** Reach the first string copy with checked descriptor lengths and
    computed source and destination pointers. No copy store yet. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64DriverRomBlock X64RomNameBytes X64RomBlock X64RomInstalled
  X64RomSpanBytes X64RomScanBytes X64DriverRomScan X64RomArenaBytes X64DriverRomArena
  X64RomCopyPrepBytes X64RomCopyPrepSource X64RomCopyWindow X64RomCopyPrepSteps
  X64RomCopyPrepRun AguaLAbiLayout AguaLPhysicalLayout AguaCheckerTable.
Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64DriverRomBlock X64RomNameBytes X64RomBlock X64RomInstalled
  X64RomSpanBytes X64RomScanBytes X64DriverRomScan X64RomArenaBytes X64DriverRomArena
  X64RomCopyPrepBytes X64RomCopyPrepSource X64RomCopyWindow X64RomCopyPrepSteps
  X64RomCopyPrepRun AguaLAbiLayout AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverRomCopyPrep.
Local Opaque checkerTable.

Definition NumericPrep b G input pins :=
  Extended G 187 25 (NumericArena b G input pins) (PrepResult b G input pins).
Lemma prep_trace {b G input pins w r t y bits v rest} :
  RomNameFits b -> NumericPrep b G input pins w r t y bits v rest ->
  drive numericExecute 212 y bits = Some (v,rest) /\ U (pc v) = b + 2437182.
Proof.
  intros Fits [Drive Boundary Result Stack]. split; [exact Drive|].
  rewrite (cp_pc _ _ _ _ _ _ Result).
  rewrite (proj2 (rom_name_addresses b Fits) 707%nat ltac:(lia)). lia.
Qed.
Lemma prep_facts b G input pins :
  SuffixFacts G 212 (NumericPrep b G input pins) (PrepResult b G input pins).
Proof. exact (extended_facts G 187 25 (NumericArena b G input pins) (PrepResult b G input pins)). Qed.

Definition prepSegment := joined span (joined scanBlock (joined arenaBlock prepBlock)).
Lemma prep_extent : firstPC prepSegment = 279%nat /\ List.length (octets prepSegment) = 428%nat.
Proof. split; reflexivity. Qed.

Theorem checker_to_copy_prep b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  Installed prepSegment b d base size sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  Continues b d G base size sp input pins (NumericPrep b G input pins).
Proof.
  intros Inputs Segment G.
  destruct (split_installed span (joined scanBlock (joined arenaBlock prepBlock))
    b d base size sp eq_refl Segment) as [SpanCode More].
  destruct (split_installed scanBlock (joined arenaBlock prepBlock)
    b d base size sp eq_refl More) as [ScanCode Rest].
  destruct (split_installed arenaBlock prepBlock b d base size sp eq_refl Rest)
    as [ArenaCode PrepCode].
  exact (continue_block (k:=25%nat) (S:=PrepResult b G input pins)
    (reader_context Inputs) PrepCode (arena_facts b G input pins)
    (checker_to_rom_arena b d target base size ip pp sp input pins extra
      Inputs SpanCode ScanCode ArenaCode)
    (fun Access Table Prefix origin u =>
      read_copy_prep b G input pins extra origin u Access Table Prefix)).
Qed.

End X64DriverRomCopyPrep.
Print Assumptions
  X64RomInstalled.split_installed
  X64RomCopyPrepSource.generated_copy_shape
  X64RomCopyPrepSource.generated_copy
  X64RomCopyWindow.range_steps
  X64RomCopyPrepSteps.shl3_zero
  X64RomCopyPrepSteps.source_pointer
  X64RomCopyPrepSteps.tier_pointer
  X64RomCopyPrepSteps.dest_pointer
  X64RomCopyPrepRun.copy_descriptors
  X64RomCopyPrepRun.read_copy_prep
  X64DriverRomCopyPrep.prep_trace
  X64DriverRomCopyPrep.checker_to_copy_prep.
