(** State-by-state equality of the two complete effects at the first
    ROM reads. The visit predicate only needs the outermost reader
    range, even for calls to functions earlier in the image. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64CheckModeBytes X64RomNamesBytes X64DecodeRM X64DecodeChecker X64SizedImage
  X64NumericExecution X64ExecutionBound X64GuardNumericBytes X64AlignedPrefix
  X64StoreNumericBytes X64StoreNumericSplit X64MatchedSegment.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64CheckModeBytes X64RomNamesBytes X64DecodeRM X64DecodeChecker X64SizedImage
  X64NumericExecution X64ExecutionBound X64GuardNumericBytes X64AlignedPrefix
  X64StoreNumericBytes X64StoreNumericSplit X64MatchedSegment.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderNumericStep.

(** These four image intervals exclude both the return site in
    intern_reserved_pins and every compiler failure destination. *)
Definition InReader b p :=
  (2437428+b <= U p < 2437594+b) \/
  (2436475+b <= U p < 2436623+b) \/
  (2122744+b <= U p < 2123049+b) \/
  (2249481+b <= U p < 2249832+b).

Lemma reader_text b p : InReader b p -> InText b p.
Proof. unfold InReader, InText. lia. Qed.

Definition ReaderPath tick b := Aligned tick (fun p => RomNamesFits b -> InReader b p).

Local Opaque numericExecute.
Theorem inside_reader tick b n Q s :
  RomNamesFits b -> ReaderPath tick b n Q s -> Aligned tick (InReader b) n Q s.
Proof.
  intros Fits. revert s. induction n as [|n IH]; intros s Path.
  - exact Path.
  - destruct Path as [Here [Step More]]. split; [exact (Here Fits)|].
    split; [exact Step|]. eapply All_mono; [exact IH|exact More].
Qed.

Lemma reader_post tick b n (P Q:state -> Prop) s :
  (forall t, P t -> Q t) -> ReaderPath tick b n P s -> ReaderPath tick b n Q s.
Proof.
  intros Next. revert s. induction n as [|n IH]; intros s Path.
  - exact (Next s Path).
  - destruct Path as [Here [Step More]]. split; [exact Here|].
    split; [exact Step|]. eapply All_mono; [exact IH|exact More].
Qed.

Lemma reader_then tick b n k (P Q:state -> Prop) s :
  ReaderPath tick b n P s -> (forall t, P t -> ReaderPath tick b k Q t) ->
  ReaderPath tick b (n+k) Q s.
Proof. exact (aligned_then tick (fun p => RomNamesFits b -> InReader b p) n k P Q s). Qed.

Definition ReaderCode symbols p xs width op :=
  forall d, BytesAt (dmem d) p xs -> List.length xs = width -> (width <= 15)%nat ->
    numericExecute (State d p) = EffectAt symbols p (offset p width) op d.

Lemma exact_code symbols p xs width op :
  decodeAt symbols (targetName op) p xs = Some (op,width) ->
  ReaderCode symbols p xs width op.
Proof.
  intros Decode d Bytes Size Short. subst width.
  exact (numeric_single symbols p xs op d Bytes Short Decode).
Qed.

(** The local decoder reads unsigned 64-bit immediates. The numeric
    decoder reads signed immediates. Their effects coincide after W. *)
Lemma move_code symbols p xs r z :
  decodeAt symbols (targetName (Mov64 (Reg r) (Imm (signed64 z)))) p xs =
    Some (Mov64 (Reg r) (Imm (signed64 z)),10%nat) ->
  ReaderCode symbols p xs 10 (Mov64 (Reg r) (Imm z)).
Proof.
  intros Decode d Bytes Size Short.
  pose proof (exact_code symbols p xs 10 (Mov64 (Reg r) (Imm (signed64 z)))
    Decode d Bytes Size Short) as Actual.
  unfold EffectAt in Actual |- *.
  cbn [interp readOp] in Actual |- *. rewrite wide_word in Actual. exact Actual.
Qed.

Local Lemma hash_payload :
  signedLE 8 [B 37; B 35; B 34; B 132; B 228; B 156; B 242; B 203] =
    Some (signed64 14695981039346656037).
Proof.
  assert (Size : 2 ^ (8 * Z.of_nat 8) = wordModulus) by (vm_compute; reflexivity).
  assert (Half : wordModulus / 2 = halfModulus) by (vm_compute; reflexivity).
  unfold signedLE. rewrite Size.
  cbv beta iota zeta delta [Nat.eqb orb]. rewrite Half. vm_compute. reflexivity.
Qed.

Local Lemma factor_payload :
  signedLE 8 [B 21; B 124; B 74; B 127; B 185; B 121; B 55; B 158] =
    Some (signed64 11400714819323198485).
Proof.
  assert (Size : 2 ^ (8 * Z.of_nat 8) = wordModulus) by (vm_compute; reflexivity).
  assert (Half : wordModulus / 2 = halfModulus) by (vm_compute; reflexivity).
  unfold signedLE. rewrite Size.
  cbv beta iota zeta delta [Nat.eqb orb]. rewrite Half. vm_compute. reflexivity.
Qed.

Local Opaque signedLE signed64.
Lemma seed_code symbols p :
  ReaderCode symbols p
    [B 72; B 184; B 37; B 35; B 34; B 132; B 228; B 156; B 242; B 203]
    10 (Mov64 (Reg RAX) (Imm 14695981039346656037)).
Proof.
  apply move_code.
  change (widen 2 (match signedLE 8 [B 37; B 35; B 34; B 132; B 228; B 156; B 242; B 203] with
    | Some v => Some (Mov64 (Reg RAX) (Imm v),8%nat) | None => None end) = Some (Mov64 (Reg RAX) (Imm (signed64 14695981039346656037)),10%nat)).
  now rewrite hash_payload.
Qed.

Lemma factor_ax_code symbols p :
  ReaderCode symbols p
    [B 72; B 184; B 21; B 124; B 74; B 127; B 185; B 121; B 55; B 158]
    10 (Mov64 (Reg RAX) (Imm 11400714819323198485)).
Proof.
  apply move_code.
  change (widen 2 (match signedLE 8 [B 21; B 124; B 74; B 127; B 185; B 121; B 55; B 158] with
    | Some v => Some (Mov64 (Reg RAX) (Imm v),8%nat) | None => None end) = Some (Mov64 (Reg RAX) (Imm (signed64 11400714819323198485)),10%nat)).
  now rewrite factor_payload.
Qed.

Lemma factor_r13_code symbols p :
  ReaderCode symbols p
    [B 73; B 189; B 21; B 124; B 74; B 127; B 185; B 121; B 55; B 158]
    10 (Mov64 (Reg R13) (Imm 11400714819323198485)).
Proof.
  apply move_code.
  change (widen 2 (match signedLE 8 [B 21; B 124; B 74; B 127; B 185; B 121; B 55; B 158] with
    | Some v => Some (Mov64 (Reg R13) (Imm v),8%nat) | None => None end) = Some (Mov64 (Reg R13) (Imm (signed64 11400714819323198485)),10%nat)).
  now rewrite factor_payload.
Qed.

Lemma reader_step tick b n Q symbols p next xs width op d :
  (RomNamesFits b -> InReader b p) ->
  BytesAt (dmem d) p xs -> List.length xs = width -> (width <= 15)%nat ->
  offset p width = next ->
  ReaderCode symbols p xs width op ->
  tick (State d p) = EffectAt symbols p next op d ->
  All (ReaderPath tick b n Q) (interp symbols next op d
    (fun t => Done (State t next)) (fun a t => Done (State t a))) ->
  ReaderPath tick b (Datatypes.S n) Q (State d p).
Proof.
  intros Inside Bytes Size Short Link Code Small Next.
  split; [exact Inside|]. rewrite Small. split; [|exact Next].
  rewrite <- Link. exact (Code d Bytes Size Short).
Qed.
End X64ReaderNumericStep.
