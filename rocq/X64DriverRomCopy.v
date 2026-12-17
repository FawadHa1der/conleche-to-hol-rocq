(** The first two character stores of the parent reader from the
    complete mapped checker text. The stores preserve code placement,
    even though they are outside the reader's stack. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64ExecutionBound X64NumericExecution
  X64MainMoves X64SetupStoreBytes X64CheckModeBytes X64CheckModeFrame
  X64AbiOverlay X64TextImage X64LinkedBlocks X64CheckerGroup036
  X64RomNameBytes X64RomBlock X64RomBlockFrame X64DriverRomChild
  X64DriverRomBlock X64DriverRomScan X64DriverRomCopyPrep X64RomMappedPrep
  X64RomMappedChunk X64RomCopyPrepRun X64RomCopyBytes X64RomCopyStore X64RomCopySteps X64RomCopyRun
  AguaLCheckerImage AguaLAbiLayout AguaLPhysicalLayout AguaCheckerTable.
Import X64Words X64 X64Memory X64ExecutionBound X64NumericExecution
  X64MainMoves X64SetupStoreBytes X64CheckModeBytes X64CheckModeFrame
  X64AbiOverlay X64TextImage X64LinkedBlocks X64RomNameBytes X64RomBlock
  X64RomBlockFrame X64DriverRomChild X64DriverRomBlock X64DriverRomScan
  X64DriverRomCopyPrep X64RomMappedPrep X64RomMappedChunk X64RomCopyPrepRun
  X64RomCopyBytes X64RomCopyStore X64RomCopyRun AguaLCheckerImage
  AguaLAbiLayout AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverRomCopy.
Local Opaque checkerText checkerTable.

Definition NumericCopy b G input pins :=
  Extended G 212 17 (NumericPrep b G input pins) (CopyResult b G input pins).

Lemma copy_trace {b G input pins w r t y bits v rest} :
  RomNameFits b -> NumericCopy b G input pins w r t y bits v rest ->
  drive numericExecute 229 y bits = Some (v,rest) /\ U (pc v) = b + 2437224.
Proof.
  intros Fits [Drive Boundary Result Stack]. split; [exact Drive|].
  rewrite (copy_pc _ _ _ _ _ _ Result).
  rewrite (proj2 (rom_name_addresses b Fits) 749%nat ltac:(lia)). lia.
Qed.

Lemma copy_facts b G input pins :
  SuffixFacts G 229 (NumericCopy b G input pins) (CopyResult b G input pins).
Proof. exact (extended_facts G 212 17 (NumericPrep b G input pins) (CopyResult b G input pins)). Qed.

Lemma append_copy b d G base size sp input pins extra :
  ReaderContext b d G base size sp input pins extra ->
  (forall q, CodeOutside base size sp q -> OffArena G q) ->
  Installed copyBlock b d base size sp ->
  Continues b d G base size sp input pins (NumericPrep b G input pins) ->
  Continues b d G base size sp input pins (NumericCopy b G input pins).
Proof.
  intros [Layout Table Match Fits Parent Off Word] Away [Image Place] Prior Q Continue.
  assert (Access : FrameAccess copyBlock b G).
  { constructor; [exact Layout|exact Parent|]. intros i H. exact (Off _ (Place i H)). }
  assert (Safe : Protected b G).
  { intros i H. exact (Away _ (Place i H)). }
  pose proof (Prior (fun _ => True) (fun _ _ _ _ _ _ _ _ _ => I)) as Prefix.
  unfold ThroughBlock in Prefix |- *.
  eapply (map_miss b d G base size sp input pins); [|exact Prefix].
  intros w0 r0 t0 x y _ _ _ _ _ Before bits.
  destruct (Before bits) as [w [r [t [u [mid [Previous [Saved _]]]]]]].
  destruct (prep_facts b G input pins) as [Facts].
  destruct (Facts w r t y bits u mid Previous) as [Drive [Result Stack]].
  assert (Loaded : BlockImage copyBlock b (dmem (machine u))).
  { apply (block_frame Image). intros i H. exact (Saved _ (Place i H)). }
  destruct (read_copy b G input pins extra (machine w) u Access Safe Table Match Result Loaded mid)
    as [v [rest [Last [After [SP Keep]]]]].
  assert (Done : NumericCopy b G input pins w r t y bits v rest).
  { constructor.
    - exact (drive_more numericExecute 212 17 y bits u mid v rest Drive Last).
    - exists u,mid. exact (conj Previous Last).
    - exact After.
    - rewrite SP. exact Stack. }
  assert (Kept : forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q).
  { intros q Out. exact (eq_trans (Keep q (Off q Out) (Away q Out)) (Saved q Out)). }
  exists w,r,t,v,rest. exact (conj Done (conj Kept (Continue w r t y bits v rest Done Kept))).
Qed.

Lemma copy_piece :
  firstn 42 (skipn 747 (blockBytes X64CheckerBytes0362.linkedBlock)) =
    map B (octets copyBlock).
Proof.
  change (firstn 42 (skipn 747 (List.concat X64CheckerBytes0362.rows)) =
    map B (octets copyBlock)).
  vm_compute. reflexivity.
Qed.

Lemma copy_image b m :
  BytesAt m (W (1500476+b)) checkerText -> BlockImage copyBlock b m.
Proof.
  intro Loaded.
  pose proof (subpiece_loaded _ _ _ 747 42 (chunk_loaded b m Loaded)) as Piece.
  assert (Address : offset (W (2436435+b)) 747 = romNameOffset b (firstPC copyBlock)).
  { rewrite rom_name_address. unfold offset. rewrite U_W, W_add_mod. f_equal.
    change (2436435 + b + 747 = b + 2436475 + 707). lia. }
  rewrite Address, copy_piece in Piece. exact Piece.
Qed.

Theorem mapped_copy b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  Continues b d G base size sp input pins (NumericCopy b G input pins).
Proof.
  intros Inputs Low High Loaded Apart G.
  pose proof (reader_context Inputs) as Ctx.
  refine (append_copy b d G base size sp input pins extra Ctx
    (fun q => code_off b d target base size ip pp sp input pins extra q Inputs) _
    (mapped_copy_prep b d target base size ip pp sp input pins extra Inputs Low High Loaded Apart)).
  split; [exact (copy_image b _ Loaded)|].
  refine (block_in_text copyBlock b base size ip _ pp _ sp (ctx_fits _ _ _ _ _ _ _ _ _ Ctx) _ Apart).
  change (707 + 42 <= 949)%nat. lia.
Qed.

End X64DriverRomCopy.
Print Assumptions
  X64RomCopyStore.write
  X64RomCopySteps.one_copy
  X64RomCopyRun.read_copy
  X64DriverRomCopy.copy_trace
  X64DriverRomCopy.mapped_copy.
