(** Carry the first string cursor update and its prepared arguments
    through the same driver prefix and mapped checker text. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64ExecutionBound X64NumericExecution
  X64MainMoves X64SetupStoreBytes X64CheckModeBytes X64CheckModeFrame
  X64AbiOverlay X64TextImage X64LinkedBlocks X64CheckerGroup036
  X64RomNameBytes X64RomBlock X64RomBlockFrame X64DriverRomChild
  X64DriverRomBlock X64DriverRomScan X64DriverRomCopy X64RomMappedPrep
  X64RomMappedChunk X64RomCopyRun X64RomCommitBytes X64RomCommitFrame X64RomCommitRun
  X64RomCommitSource X64RomCommitSteps
  AguaLCheckerImage AguaLAbiLayout AguaLPhysicalLayout AguaCheckerTable.
Import X64Words X64 X64Memory X64ExecutionBound X64NumericExecution
  X64MainMoves X64SetupStoreBytes X64CheckModeBytes X64CheckModeFrame
  X64AbiOverlay X64TextImage X64LinkedBlocks X64RomNameBytes X64RomBlock
  X64RomBlockFrame X64DriverRomChild X64DriverRomBlock X64DriverRomScan
  X64DriverRomCopy X64RomMappedPrep X64RomMappedChunk X64RomCopyRun
  X64RomCommitBytes X64RomCommitFrame X64RomCommitRun AguaLCheckerImage
  AguaLAbiLayout AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverRomCommit.
Local Opaque checkerText checkerTable.

Definition NumericCommit b G input pins :=
  Extended G 229 8 (NumericCopy b G input pins) (CommitResult b G input pins).

Lemma commit_trace {b G input pins w r t y bits v rest} :
  RomNameFits b -> NumericCommit b G input pins w r t y bits v rest ->
  drive numericExecute 237 y bits = Some (v,rest) /\ U (pc v) = b + 2437266.
Proof.
  intros Fits [Drive Boundary Result Stack]. split; [exact Drive|].
  rewrite (cm_pc _ _ _ _ _ _ Result).
  rewrite (proj2 (rom_name_addresses b Fits) 791%nat ltac:(lia)). lia.
Qed.

Lemma commit_facts b G input pins :
  SuffixFacts G 237 (NumericCommit b G input pins) (CommitResult b G input pins).
Proof. exact (extended_facts G 229 8 (NumericCopy b G input pins) (CommitResult b G input pins)). Qed.

Lemma append_commit b d G base size sp input pins extra :
  ReaderContext b d G base size sp input pins extra ->
  (forall q, CodeOutside base size sp q -> OffControl G q) ->
  Installed commitBlock b d base size sp ->
  Continues b d G base size sp input pins (NumericCopy b G input pins) ->
  Continues b d G base size sp input pins (NumericCommit b G input pins).
Proof.
  intros [Layout Table Match Fits Parent Off Word] Away [Image Place] Prior Q Continue.
  assert (Safe : ProtectedCommit b G).
  { intros i H. exact (conj (Away _ (Place i H)) (Off _ (Place i H))). }
  pose proof (Prior (fun _ => True) (fun _ _ _ _ _ _ _ _ _ => I)) as Prefix.
  unfold ThroughBlock in Prefix |- *.
  eapply (map_miss b d G base size sp input pins); [|exact Prefix].
  intros w0 r0 t0 x y _ _ _ _ _ Before bits.
  destruct (Before bits) as [w [r [t [u [mid [Previous [Saved _]]]]]]].
  destruct (copy_facts b G input pins) as [Facts].
  destruct (Facts w r t y bits u mid Previous) as [Drive [Result Stack]].
  assert (Loaded : BlockImage commitBlock b (dmem (machine u))).
  { apply (block_frame Image). intros i H. exact (Saved _ (Place i H)). }
  destruct (read_commit b G input pins (machine w) u Layout Table Safe Result Loaded mid)
    as [v [rest [Last [After [SP Keep]]]]].
  assert (Done : NumericCommit b G input pins w r t y bits v rest).
  { constructor.
    - exact (drive_more numericExecute 229 8 y bits u mid v rest Drive Last).
    - exists u,mid. exact (conj Previous Last).
    - exact After.
    - rewrite SP. exact Stack. }
  assert (Kept : forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q).
  { intros q Out. exact (eq_trans (Keep q (Off q Out) (Away q Out)) (Saved q Out)). }
  exists w,r,t,v,rest. exact (conj Done (conj Kept (Continue w r t y bits v rest Done Kept))).
Qed.

Lemma commit_piece :
  firstn 42 (skipn 789 (blockBytes X64CheckerBytes0362.linkedBlock)) =
    map B (octets commitBlock).
Proof.
  change (firstn 42 (skipn 789 (List.concat X64CheckerBytes0362.rows)) =
    map B (octets commitBlock)).
  vm_compute. reflexivity.
Qed.

Lemma commit_image b m :
  BytesAt m (W (1500476+b)) checkerText -> BlockImage commitBlock b m.
Proof.
  intro Loaded.
  pose proof (subpiece_loaded _ _ _ 789 42 (chunk_loaded b m Loaded)) as Piece.
  assert (Address : offset (W (2436435+b)) 789 = romNameOffset b (firstPC commitBlock)).
  { rewrite rom_name_address. unfold offset. rewrite U_W, W_add_mod. f_equal.
    change (2436435 + b + 789 = b + 2436475 + 749). lia. }
  rewrite Address, commit_piece in Piece. exact Piece.
Qed.

Theorem mapped_commit b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  Continues b d G base size sp input pins (NumericCommit b G input pins).
Proof.
  intros Inputs Low High Loaded Apart G.
  pose proof (reader_context Inputs) as Ctx.
  refine (append_commit b d G base size sp input pins extra Ctx
    (fun q => away_control b d target base size ip pp sp input pins extra q Inputs) _
    (mapped_copy b d target base size ip pp sp input pins extra Inputs Low High Loaded Apart)).
  split; [exact (commit_image b _ Loaded)|].
  refine (block_in_text commitBlock b base size ip _ pp _ sp (ctx_fits _ _ _ _ _ _ _ _ _ Ctx) _ Apart).
  change (749 + 42 <= 949)%nat. lia.
Qed.

End X64DriverRomCommit.
Print Assumptions
  X64RomCommitSource.generated_cursor_shape
  X64RomCommitSource.generated_string_shape
  X64RomCommitSource.generated_commit
  X64RomCommitSteps.write_and_spill
  X64RomCommitFrame.commit_word
  X64RomCommitRun.read_commit
  X64DriverRomCommit.commit_trace
  X64DriverRomCommit.mapped_commit.
