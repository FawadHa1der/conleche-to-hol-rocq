(** The reader reaches the first intern_nstr call in the same mapped
    text. The push changes the available stack by eight bytes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64ExecutionBound X64NumericExecution
  X64MainMoves X64SetupStoreBytes X64CheckModeBytes X64CheckModeFrame
  X64AbiOverlay X64TextImage X64LinkedBlocks X64CheckerGroup036
  X64RomNameBytes X64RomBlock X64RomBlockFrame X64DriverRomChild
  X64DriverRomBlock X64DriverRomScan X64DriverRomCommit X64RomMappedPrep
  X64RomMappedChunk X64RomStringCallBytes X64RomStringCallRun
  AguaLCheckerImage AguaLAbiLayout AguaLPhysicalLayout AguaCheckerTable.
Import X64Words X64 X64Memory X64ExecutionBound X64NumericExecution
  X64MainMoves X64SetupStoreBytes X64CheckModeBytes X64CheckModeFrame
  X64AbiOverlay X64TextImage X64LinkedBlocks X64RomNameBytes X64RomBlock
  X64RomBlockFrame X64DriverRomChild X64DriverRomBlock X64DriverRomScan
  X64DriverRomCommit X64RomMappedPrep X64RomMappedChunk
  X64RomStringCallBytes X64RomStringCallRun AguaLCheckerImage
  AguaLAbiLayout AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverRomStringCall.
Local Opaque checkerText checkerTable.

Record NumericStringCall b G input pins w r t y bits v rest : Prop := {
  sc_drive : drive numericExecute 240 y bits = Some (v,rest);
  sc_boundary : exists u mid, NumericCommit b G input pins w r t y bits u mid /\
    drive numericExecute 3 u mid = Some (v,rest);
  sc_result : StringEntryResult b G input pins (machine w) v
}.

Lemma string_call_trace {b G input pins w r t y bits v rest} :
  RomNameFits b -> NumericStringCall b G input pins w r t y bits v rest ->
  drive numericExecute 240 y bits = Some (v,rest) /\ U (pc v) = b + 2123443 /\
  load 8 (dmem (machine v)) (regs (machine v) RSP) = Some (b + 2437281).
Proof.
  intros Fits [Drive Boundary Result]. split; [exact Drive|]. split.
  - rewrite (se_pc _ _ _ _ _ _ Result). exact (string_target b Fits).
  - rewrite (se_ret _ _ _ _ _ _ Result), (string_return b Fits). reflexivity.
Qed.

Lemma append_string_call b d G base size sp input pins extra :
  ReaderContext b d G base size sp input pins extra ->
  Installed stringCallBlock b d base size sp ->
  Continues b d G base size sp input pins (NumericCommit b G input pins) ->
  Continues b d G base size sp input pins (NumericStringCall b G input pins).
Proof.
  intros [Layout Table Match Fits Parent Off Word] [Image Place] Prior Q Continue.
  pose proof (Prior (fun _ => True) (fun _ _ _ _ _ _ _ _ _ => I)) as Prefix.
  unfold ThroughBlock in Prefix |- *.
  eapply (map_miss b d G base size sp input pins); [|exact Prefix].
  intros w0 r0 t0 x y _ _ _ _ _ Before bits.
  destruct (Before bits) as [w [r [t [u [mid [Previous [Saved _]]]]]]].
  destruct (commit_facts b G input pins) as [Facts].
  destruct (Facts w r t y bits u mid Previous) as [Drive [Result Stack]].
  assert (Loaded : BlockImage stringCallBlock b (dmem (machine u))).
  { apply (block_frame Image). intros i H. exact (Saved _ (Place i H)). }
  destruct (read_string_call b G input pins (machine w) u Layout Result Stack Loaded mid)
    as [v [rest [Last [After Keep]]]].
  assert (Done : NumericStringCall b G input pins w r t y bits v rest).
  { constructor.
    - exact (drive_more numericExecute 237 3 y bits u mid v rest Drive Last).
    - exists u,mid. exact (conj Previous Last).
    - exact After. }
  assert (Kept : forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q).
  { intros q Out. exact (eq_trans (Keep q (Off q Out)) (Saved q Out)). }
  exists w,r,t,v,rest. exact (conj Done (conj Kept (Continue w r t y bits v rest Done Kept))).
Qed.

Lemma string_call_piece :
  firstn 15 (skipn 831 (blockBytes X64CheckerBytes0362.linkedBlock)) =
    map B (octets stringCallBlock).
Proof.
  change (firstn 15 (skipn 831 (List.concat X64CheckerBytes0362.rows)) =
    map B (octets stringCallBlock)).
  vm_compute. reflexivity.
Qed.

Lemma string_call_image b m :
  BytesAt m (W (1500476+b)) checkerText -> BlockImage stringCallBlock b m.
Proof.
  intro Loaded.
  pose proof (subpiece_loaded _ _ _ 831 15 (chunk_loaded b m Loaded)) as Piece.
  assert (Address : offset (W (2436435+b)) 831 = romNameOffset b (firstPC stringCallBlock)).
  { rewrite rom_name_address. unfold offset. rewrite U_W, W_add_mod. f_equal.
    change (2436435 + b + 831 = b + 2436475 + 791). lia. }
  rewrite Address, string_call_piece in Piece. exact Piece.
Qed.

Theorem mapped_string_call b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  Continues b d G base size sp input pins (NumericStringCall b G input pins).
Proof.
  intros Inputs Low High Loaded Apart G.
  pose proof (reader_context Inputs) as Ctx.
  refine (append_string_call b d G base size sp input pins extra Ctx _
    (mapped_commit b d target base size ip pp sp input pins extra Inputs Low High Loaded Apart)).
  split; [exact (string_call_image b _ Loaded)|].
  refine (block_in_text stringCallBlock b base size ip _ pp _ sp (ctx_fits _ _ _ _ _ _ _ _ _ Ctx) _ Apart).
  change (791 + 15 <= 949)%nat. lia.
Qed.
End X64DriverRomStringCall.
Print Assumptions
  X64RomStringCallBytes.op_795
  X64RomStringCallBytes.op_801
  X64RomStringCallRun.string_steps
  X64RomStringCallRun.read_string_call
  X64DriverRomStringCall.string_call_trace
  X64DriverRomStringCall.mapped_string_call.
