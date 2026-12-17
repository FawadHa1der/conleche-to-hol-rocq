(** Pair the two decoders of ca_f_presize_tables. The offset of each
    instruction is bounded using its successful decoding from the pinned
    block. Numeric and local ticks have identical access and choice trees.
    The no-wrap range is used only for the text-address bound. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckModeBytes X64CheckAPinBytes X64PresizeBytes
  X64PresizeBodyBytes X64PresizeOps X64DecodeRM X64DecodeChecker X64SizedImage
  X64ExecutionBound X64NumericExecution X64GuardNumericBytes X64AlignedPrefix
  X64StoreNumericBytes X64StoreNumericSplit X64MatchedSegment AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckModeBytes X64CheckAPinBytes X64PresizeBytes
  X64PresizeBodyBytes X64PresizeOps X64DecodeRM X64DecodeChecker X64SizedImage
  X64ExecutionBound X64NumericExecution X64GuardNumericBytes X64AlignedPrefix
  X64StoreNumericBytes X64StoreNumericSplit X64MatchedSegment AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeNumericBytes.

Definition totalTick b s := execute (totalExecutable b (dmem (machine s))) s.
Definition total_post_bits b := drive_post (totalTick b) (totalRun b)
  (fun _ _ H => H) (fun _ _ _ H => H).
Definition TotalPath b := Aligned (totalTick b) (fun p => TotalFits b -> InText b p).

Local Opaque numericExecute.
Theorem presize_aligned b n Q s :
  TotalFits b -> TotalPath b n Q s -> Aligned (totalTick b) (InText b) n Q s.
Proof.
  intros Fits. revert s. induction n as [|n IH]; intros s Path.
  - exact Path.
  - destruct Path as [Here [Step More]]. split; [exact (Here Fits)|].
    split; [exact Step|]. eapply All_mono; [exact IH|exact More].
Qed.

Definition TotalCode b i w op :=
  TotalEncoding b i w op /\
  decodeAt (totalLabels b) (targetName op) (presizeOffset b i) (totalPiece i w) =
    Some (op,w).

Lemma checked_op {b i w op} (Small : TotalEncoding b i w op)
    (Full : decodeAt (totalLabels b) (targetName op) (presizeOffset b i) (totalPiece i w) =
       Some (op,w)) : TotalCode b i w op.
Proof. exact (conj Small Full). Qed.

Lemma code_inside b i w op : TotalEncoding b i w op -> (i < 804)%nat.
Proof.
  intros [_ [_ Decode]]. specialize (Decode []).
  destruct (Nat.lt_ge_cases i 804) as [Inside|Outside]; [exact Inside|].
  unfold totalPiece in Decode.
  rewrite skipn_all2 in Decode by (rewrite length_map, total_size; exact Outside).
  destruct w; discriminate Decode.
Qed.

Lemma total_pair_step b n Q d i w op :
  TotalCode b i w op -> TotalImage b (dmem d) ->
  All (TotalPath b n Q)
    (interp (totalLabels b) (presizeOffset b (i+w)) op d
      (fun t => Done (State t (presizeOffset b (i+w)))) (fun a t => Done (State t a))) ->
  TotalPath b (Datatypes.S n) Q (State d (presizeOffset b i)).
Proof.
  intros [Enc Full] Image Next.
  pose proof (code_inside b i w op Enc) as Inside.
  pose proof (total_fetch b _ i w op Enc Image) as Fetch.
  destruct Enc as [Size [Width _]].
  assert (Small : totalTick b (State d (presizeOffset b i)) =
    EffectAt (totalLabels b) (presizeOffset b i) (presizeOffset b (i+w)) op d).
  { unfold totalTick, execute, totalExecutable. cbn [fetch machine pc].
    rewrite Fetch. reflexivity. }
  split.
  - intro Fits. cbn [pc]. unfold InText.
    rewrite (total_unsigned b i Fits ltac:(lia)). lia.
  - rewrite Small. split; [|exact Next].
    assert (Read : decodeAt (totalLabels b) (targetName op) (presizeOffset b i)
      (totalPiece i w) = Some (op,List.length (totalPiece i w))) by (now rewrite Size).
    pose proof (numeric_single (totalLabels b) (presizeOffset b i) (totalPiece i w) op d
      (subpiece_loaded _ _ _ i w Image) ltac:(lia) Read) as Actual.
    rewrite Size in Actual. unfold presizeOffset in Actual. rewrite offset_add in Actual.
    exact Actual.
Qed.

(** Relative branches at the actual slide. Labels of the end and skip
    alternatives may refer to the same instruction. *)
Local Lemma presize_transferred b i width f name delta :
  totalTransfer b (presizeOffset b i) width f name delta = Some (f name,width) ->
  (if eqb (add (offset (presizeOffset b i) width) (W delta)) (totalLabels b name)
   then Some (f name,width) else None) = Some (f name,width).
Proof.
  unfold totalTransfer. intro H.
  exact (@eq_ind_r word (W (U (presizeOffset b i) + Z.of_nat width + delta))
    (fun p => (if eqb p (totalLabels b name) then Some (f name,width) else None)
       = Some (f name,width))
    H (add (offset (presizeOffset b i) width) (W delta))
    (X64MatchedSegment.relative_address (presizeOffset b i) width delta)).
Qed.

Lemma total_local_dest b i w (f:string -> instruction) name delta k :
  totalLabels b name = presizeOffset b k ->
  Z.of_nat i + Z.of_nat w + delta = Z.of_nat k ->
  (if eqb (add (offset (presizeOffset b i) w) (W delta)) (totalLabels b name)
   then Some (f name,w) else None) = Some (f name,w).
Proof.
  intros Label Target.
  refine (presize_transferred b i w f name delta (total_transfer b i w f name delta _)).
  rewrite Label, presize_address. f_equal. lia.
Qed.

Lemma total_error_dest b i w delta :
  totalTransfer b (presizeOffset b i) w (JumpIf CAE) "ca_error" delta =
    Some (JumpIf CAE "ca_error",w) ->
  (if eqb (add (offset (presizeOffset b i) w) (W delta)) (totalLabels b "ca_error")
   then Some (JumpIf CAE "ca_error",w) else None) = Some (JumpIf CAE "ca_error",w).
Proof. exact (presize_transferred b i w (JumpIf CAE) "ca_error" delta). Qed.

(** The only 64-bit literal is the 2^60 bound. Keep the shift and
    signed threshold separate from the full instruction decoder. *)
Local Lemma presize_limit_value :
  signedLE 8 [B 0; B 0; B 0; B 0; B 0; B 0; B 0; B 16] = Some 1152921504606846976.
Proof.
  assert (Size : 2 ^ (8 * Z.of_nat 8) = wordModulus) by (vm_compute; reflexivity).
  assert (Half : wordModulus / 2 = halfModulus) by (vm_compute; reflexivity).
  unfold signedLE. rewrite Size.
  cbv beta iota zeta delta [Nat.eqb orb]. rewrite Half. vm_compute. reflexivity.
Qed.

Local Opaque signedLE.
Lemma presize_limit_decode b p :
  let op := Mov64 (Reg RAX) (Imm 1152921504606846976) in
  decodeAt (totalLabels b) (targetName op) p
    [B 72; B 184; B 0; B 0; B 0; B 0; B 0; B 0; B 0; B 16] = Some (op,10%nat).
Proof.
  intro op.
  change (widen 2 (match signedLE 8 [B 0; B 0; B 0; B 0; B 0; B 0; B 0; B 16] with
    | Some v => Some (Mov64 (Reg RAX) (Imm v),8%nat) | None => None end) = Some (op,10%nat)).
  now rewrite presize_limit_value.
Qed.
End X64PresizeNumericBytes.
