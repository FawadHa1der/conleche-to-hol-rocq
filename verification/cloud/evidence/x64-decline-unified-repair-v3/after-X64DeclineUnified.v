(** SOURCE DRAFT: not compiled or kernel accepted.

    Fetch the exact decline-path instruction bytes from the SAME partial
    byte memory used by the scalar instruction semantics and RET. The only
    code-loading premise states the 140 literal bytes at their actual PIE
    image addresses. Each step rereads at most ten bytes from its CURRENT
    data memory; there is no cached immutable executable fetch oracle.

    This is a modeled code/data-memory bridge, not hardware, ELF loading,
    canonical-address, permission, fault or whole-checker correctness. The
    six instruction operations still use the existing scalar semantics.
    The checked X64DeclineBytes source and its literal image are unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool
  Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Abi X64DeclineBytes.
Import ListNotations X64Words X64 X64Abi X64DeclineBytes.
Open Scope string_scope.
Open Scope Z_scope.
Set Implicit Arguments.
Module X64DeclineUnified.

(** One concrete loading condition. Values outside this image are free;
    the return-word premise below refers to this same memory. *)
Definition CodeImage loadBias (m : memory) : Prop :=
  forall offset, (offset < 140)%nat ->
    m (imagePC loadBias offset) = Some (B (nth offset imageBytes 0)).

Fixpoint memoryBytes loadBias (m : memory) (offset count : nat) : option (list Z) :=
  match count with
  | O => Some []
  | Datatypes.S count =>
    match m (imagePC loadBias offset), memoryBytes loadBias m (Datatypes.S offset) count with
    | Some b, Some tail => Some (UB b :: tail)
    | _, _ => None
    end
  end.
Fixpoint imageWindow (offset count : nat) : list Z :=
  match count with
  | O => []
  | Datatypes.S count => nth offset imageBytes 0 :: imageWindow (Datatypes.S offset) count
  end.
Definition fetchWidth (offset : nat) : nat := Nat.min 10 (140 - offset).

Lemma image_nth_bounds offset : (offset < 140)%nat ->
  0 <= nth offset imageBytes 0 < 256.
Proof.
  intro Bound. pose proof image_byte_bounds as Valid.
  rewrite forallb_forall in Valid.
  assert (Member : In (nth offset imageBytes 0) imageBytes).
  { apply nth_In. rewrite image_length; exact Bound. }
  specialize (Valid _ Member). unfold byteValid in Valid.
  apply andb_true_iff in Valid; destruct Valid as [Lower Upper].
  apply Z.leb_le in Lower; apply Z.ltb_lt in Upper; lia.
Qed.
Lemma memory_bytes_loaded loadBias m offset count : CodeImage loadBias m ->
  (offset + count <= 140)%nat ->
  memoryBytes loadBias m offset count = Some (imageWindow offset count).
Proof.
  revert offset. induction count as [|count IH]; intros offset Loaded Bound; [reflexivity|].
  cbn [memoryBytes imageWindow].
  rewrite (Loaded offset ltac:(lia)), (IH (Datatypes.S offset) Loaded ltac:(lia)).
  rewrite UB_B, Z.mod_small by (apply image_nth_bounds; lia). reflexivity.
Qed.
Lemma fetch_width_bound offset : (offset < 140)%nat ->
  (offset + fetchWidth offset <= 140)%nat.
Proof. intro Bound; unfold fetchWidth; pose proof (Nat.le_min_r 10 (140-offset)); lia. Qed.

Definition memoryFetch loadBias (m : memory) (position : word) : option (instruction * word) :=
  let offset := U position - (loadBias + startVirtual) in
  if (0 <=? offset) && (offset <? 140) then
    let index := Z.to_nat offset in
    match memoryBytes loadBias m index (fetchWidth index) with
    | None => None
    | Some window =>
      match decodeSmall window with
      | Some decoded => resolveDecoded loadBias index decoded
      | None => None
      end
    end
  else None.

Lemma memory_fetch_window loadBias m offset :
  ImageFits loadBias -> CodeImage loadBias m -> (offset < 140)%nat ->
  memoryFetch loadBias m (imagePC loadBias offset) =
  match decodeSmall (imageWindow offset (fetchWidth offset)) with
  | Some decoded => resolveDecoded loadBias offset decoded | None => None end.
Proof.
  intros Fits Loaded Bound. unfold memoryFetch.
  rewrite image_pc_unsigned by (try exact Fits; lia).
  replace (loadBias + startVirtual + Z.of_nat offset - (loadBias + startVirtual))
    with (Z.of_nat offset) by lia.
  rewrite Nat2Z.id.
  assert (Lower : (0 <=? Z.of_nat offset) = true) by (apply Z.leb_le; lia).
  assert (Upper : (Z.of_nat offset <? 140) = true) by (apply Z.ltb_lt; lia).
  rewrite Lower, Upper. cbn [andb].
  rewrite memory_bytes_loaded by (try exact Loaded; apply fetch_width_bound; exact Bound).
  reflexivity.
Qed.

(** These finite-prefix equalities use the OLD literal image and OLD
    decoder, without assuming a decoded instruction at a theorem endpoint. *)
Lemma window_start : decodeSmall (imageWindow 0 (fetchWidth 0)) =
  decodeSmall (skipn 0 imageBytes).
Proof. vm_compute; reflexivity. Qed.
Lemma window_compare : decodeSmall (imageWindow 10 (fetchWidth 10)) =
  decodeSmall (skipn 10 imageBytes).
Proof. vm_compute; reflexivity. Qed.
Lemma window_branch : decodeSmall (imageWindow 13 (fetchWidth 13)) =
  decodeSmall (skipn 13 imageBytes).
Proof. vm_compute; reflexivity. Qed.
Lemma window_zero : decodeSmall (imageWindow 125 (fetchWidth 125)) =
  decodeSmall (skipn 125 imageBytes).
Proof. vm_compute; reflexivity. Qed.
Lemma window_one : decodeSmall (imageWindow 132 (fetchWidth 132)) =
  decodeSmall (skipn 132 imageBytes).
Proof. vm_compute; reflexivity. Qed.
Lemma window_return : decodeSmall (imageWindow 139 (fetchWidth 139)) =
  decodeSmall (skipn 139 imageBytes).
Proof. vm_compute; reflexivity. Qed.

Definition DeclinePC loadBias position : Prop :=
  position = imagePC loadBias 0 \/ position = imagePC loadBias 10 \/
  position = imagePC loadBias 13 \/ position = imagePC loadBias 125 \/
  position = imagePC loadBias 132 \/ position = imagePC loadBias 139.

Lemma memory_fetch_agrees loadBias m position : ImageFits loadBias -> CodeImage loadBias m ->
  DeclinePC loadBias position ->
  memoryFetch loadBias m position = fetch (imageExecutable loadBias) position.
Proof.
  intros Fits Loaded Located. destruct Located as [E|[E|[E|[E|[E|E]]]]]; subst position;
    cbn [imageExecutable fetch];
    rewrite memory_fetch_window, fetch_at by (try assumption; lia).
  - now rewrite window_start.
  - now rewrite window_compare.
  - now rewrite window_branch.
  - now rewrite window_zero.
  - now rewrite window_one.
  - now rewrite window_return.
Qed.

(** Dynamic fetch reads the current machine's memory, then uses exactly
    the existing scalar interpreter, access effects and return-word load. *)
Definition unifiedExecute loadBias (s : state) : effect state :=
  match memoryFetch loadBias (dmem (machine s)) (pc s) with
  | None => Invalid
  | Some (i, successor) => ExecAccess (pc s) successor
      (interp (imageLabels loadBias) successor i (machine s)
        (fun d => Done (State d successor)) (fun address d => Done (State d address)))
  end.
Definition unifiedStep loadBias (s : state) (Q : state -> Prop) := All Q (unifiedExecute loadBias s).
Inductive UnifiedEventually loadBias (Q : state -> Prop) : state -> Prop :=
| Unified_done : forall s, Q s -> UnifiedEventually loadBias Q s
| Unified_step : forall s P, unifiedStep loadBias s P ->
    (forall t, P t -> UnifiedEventually loadBias Q t) -> UnifiedEventually loadBias Q s.

Theorem unified_execute_agrees loadBias s : ImageFits loadBias ->
  CodeImage loadBias (dmem (machine s)) -> DeclinePC loadBias (pc s) ->
  unifiedExecute loadBias s = execute (imageExecutable loadBias) s.
Proof.
  intros Fits Loaded Located. unfold unifiedExecute, execute.
  rewrite memory_fetch_agrees by assumption. reflexivity.
Qed.
Theorem unified_step_agrees loadBias s Q : ImageFits loadBias ->
  CodeImage loadBias (dmem (machine s)) -> DeclinePC loadBias (pc s) ->
  (unifiedStep loadBias s Q <-> step (imageExecutable loadBias) s Q).
Proof. intros; unfold unifiedStep, step; rewrite unified_execute_agrees by assumption; reflexivity. Qed.

Inductive ReadOnly : instruction -> Prop :=
| ReadOnly_move : forall r z, ReadOnly (Mov64 (Reg r) (Imm z))
| ReadOnly_compare : forall r t, ReadOnly (Cmp (Reg r) (RM (Reg t)))
| ReadOnly_branch : forall condition label, ReadOnly (JumpIf condition label)
| ReadOnly_return : ReadOnly Ret.

Lemma readonly_interp_frame labels successor i d Q : ReadOnly i ->
  All Q (interp labels successor i d
    (fun next => Done (State next successor)) (fun address next => Done (State next address))) ->
  All (fun s => dmem (machine s) = dmem d /\ Q s)
    (interp labels successor i d
      (fun next => Done (State next successor)) (fun address next => Done (State next address))).
Proof.
  intros ReadOnlyInstruction. destruct ReadOnlyInstruction as [r z|r t|cc target|]; intro Next.
  - cbn [interp readOp] in *. rewrite writeReg64 in *. split; [reflexivity|exact Next].
  - cbn [interp] in *. rewrite readReg64 in *.
    cbn [readOp] in *. rewrite readReg64 in *. split; [reflexivity|exact Next].
  - cbn [interp] in *. destruct (test cc (status d)); split; [reflexivity|exact Next|reflexivity|exact Next].
  - cbn [interp] in *. unfold readMem in *.
    destruct (load 8 (dmem d) (regs d RSP)); cbn [All] in *;
      [split; [reflexivity|exact Next]|contradiction].
Qed.
Lemma decline_fetch_readonly loadBias m position : ImageFits loadBias -> CodeImage loadBias m ->
  DeclinePC loadBias position -> exists i successor,
    memoryFetch loadBias m position = Some (i, successor) /\ ReadOnly i.
Proof.
  intros Fits Loaded Located. rewrite memory_fetch_agrees by assumption.
  destruct Located as [E|[E|[E|[E|[E|E]]]]]; subst position.
  - rewrite fetch_start by exact Fits; eexists; eexists; split; [reflexivity|constructor].
  - rewrite fetch_compare by exact Fits; eexists; eexists; split; [reflexivity|constructor].
  - rewrite fetch_branch by exact Fits; eexists; eexists; split; [reflexivity|constructor].
  - rewrite fetch_zero by exact Fits; eexists; eexists; split; [reflexivity|constructor].
  - rewrite fetch_one by exact Fits; eexists; eexists; split; [reflexivity|constructor].
  - rewrite fetch_return by exact Fits; eexists; eexists; split; [reflexivity|constructor].
Qed.
Theorem unified_step_preserves_code loadBias s Q : ImageFits loadBias ->
  CodeImage loadBias (dmem (machine s)) -> DeclinePC loadBias (pc s) ->
  unifiedStep loadBias s Q ->
  unifiedStep loadBias s (fun t => dmem (machine t) = dmem (machine s) /\
    CodeImage loadBias (dmem (machine t)) /\ Q t).
Proof.
  intros Fits Loaded Located Next.
  destruct (decline_fetch_readonly Fits Loaded Located) as [i [successor [Fetch ReadOnlyInstruction]]].
  unfold unifiedStep, unifiedExecute in *; rewrite Fetch in *; cbn [All] in *.
  pose proof (@readonly_interp_frame (imageLabels loadBias) successor i (machine s) Q ReadOnlyInstruction Next) as Framed.
  eapply All_mono; [|exact Framed]. intros t [Memory Result].
  split; [exact Memory|]. split; [now rewrite Memory|exact Result].
Qed.

Lemma unified_ev_instruction loadBias Q s i successor :
  memoryFetch loadBias (dmem (machine s)) (pc s) = Some (i, successor) ->
  All (UnifiedEventually loadBias Q)
    (interp (imageLabels loadBias) successor i (machine s)
      (fun d => Done (State d successor)) (fun address d => Done (State d address))) ->
  UnifiedEventually loadBias Q s.
Proof.
  intros Fetch Next. eapply Unified_step with (P := UnifiedEventually loadBias Q); [|intros; assumption].
  unfold unifiedStep, unifiedExecute; rewrite Fetch; exact Next.
Qed.
Lemma unified_ev_movRI loadBias Q s successor r z :
  memoryFetch loadBias (dmem (machine s)) (pc s) = Some (Mov64 (Reg r) (Imm z), successor) ->
  UnifiedEventually loadBias Q (State (setReg (machine s) r (W z)) successor) ->
  UnifiedEventually loadBias Q s.
Proof.
  intros Fetch Next; eapply unified_ev_instruction; [exact Fetch|].
  cbn [interp readOp]; rewrite writeReg64; exact Next.
Qed.
Lemma unified_ev_cmpRR loadBias Q s successor r t :
  memoryFetch loadBias (dmem (machine s)) (pc s) = Some (Cmp (Reg r) (RM (Reg t)), successor) ->
  UnifiedEventually loadBias Q (State (setFlags (machine s)
    (subFlags (regs (machine s) r) (regs (machine s) t)
      (sub (regs (machine s) r) (regs (machine s) t)))) successor) ->
  UnifiedEventually loadBias Q s.
Proof.
  intros Fetch Next; eapply unified_ev_instruction; [exact Fetch|].
  cbn [interp]; rewrite readReg64; cbn [readOp]; rewrite readReg64; exact Next.
Qed.
Lemma unified_ev_branch loadBias Q s successor condition label :
  memoryFetch loadBias (dmem (machine s)) (pc s) = Some (JumpIf condition label, successor) ->
  UnifiedEventually loadBias Q (State (machine s)
    (if test condition (status (machine s)) then imageLabels loadBias label else successor)) ->
  UnifiedEventually loadBias Q s.
Proof.
  intros Fetch Next; eapply unified_ev_instruction; [exact Fetch|].
  cbn [interp]; destruct (test condition (status (machine s))); exact Next.
Qed.
Lemma unified_ev_ret loadBias Q s successor ra :
  memoryFetch loadBias (dmem (machine s)) (pc s) = Some (Ret, successor) ->
  load 8 (dmem (machine s)) (regs (machine s) RSP) = Some ra ->
  UnifiedEventually loadBias Q (State
    (setReg (machine s) RSP (add (regs (machine s) RSP) (W 8))) (W ra)) ->
  UnifiedEventually loadBias Q s.
Proof.
  intros Fetch Return Next; eapply unified_ev_instruction; [exact Fetch|].
  cbn [interp]; apply readMem_wp; exists ra; split; assumption.
Qed.

Theorem actual_unified_declines_small_region loadBias d ra :
  ImageFits loadBias -> CodeImage loadBias (dmem d) ->
  U (regs d R9) < driverNeed -> load 8 (dmem d) (regs d RSP) = Some ra ->
  UnifiedEventually loadBias
    (fun final => DeclineResult d ra final /\ CodeImage loadBias (dmem (machine final)))
    (State d (imagePC loadBias 0)).
Proof.
  intros Fits Loaded Small Return.
  eapply unified_ev_movRI.
  - rewrite memory_fetch_agrees; [apply fetch_start; exact Fits|exact Fits|exact Loaded|unfold DeclinePC; left; reflexivity].
  - eapply unified_ev_cmpRR.
    + rewrite memory_fetch_agrees; [apply fetch_compare; exact Fits|exact Fits|exact Loaded|unfold DeclinePC; right; left; reflexivity].
    + change (UnifiedEventually loadBias
        (fun final => DeclineResult d ra final /\ CodeImage loadBias (dmem (machine final)))
        (State (compared d) (imagePC loadBias 13))).
      eapply unified_ev_branch.
      * rewrite memory_fetch_agrees; [apply fetch_branch; exact Fits|exact Fits|exact Loaded|unfold DeclinePC; right; right; left; reflexivity].
      * cbn [machine]; rewrite compared_below by exact Small.
        change (UnifiedEventually loadBias
          (fun final => DeclineResult d ra final /\ CodeImage loadBias (dmem (machine final)))
          (State (compared d) (imagePC loadBias 125))).
        eapply unified_ev_movRI.
        -- rewrite memory_fetch_agrees; [apply fetch_zero; exact Fits|exact Fits|exact Loaded|unfold DeclinePC; right; right; right; left; reflexivity].
        -- eapply unified_ev_movRI.
           ++ rewrite memory_fetch_agrees; [apply fetch_one; exact Fits|exact Fits|exact Loaded|unfold DeclinePC; right; right; right; right; left; reflexivity].
           ++ eapply unified_ev_ret.
              ** rewrite memory_fetch_agrees; [apply fetch_return; exact Fits|exact Fits|exact Loaded|unfold DeclinePC; right; right; right; right; right; reflexivity].
              ** exact Return.
              ** apply Unified_done; split; [apply returned_result|exact Loaded].
Qed.
Print Assumptions actual_unified_declines_small_region.
End X64DeclineUnified.
