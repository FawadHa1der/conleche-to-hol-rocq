(** Align complete effects of the actual descriptor encodings. The local
    decoder returns an unsigned MOVABS immediate. The numeric decoder reads
    the same bits as a signed Z. They agree at word width, even with the
    high bit set. Both fetches use the current memory at each step. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64SetupTailBytes X64DecodeRM X64DecodeChecker
  X64DecodeCheckerPrefix X64SizedImage X64NumericDecode X64NumericExecution
  X64ExecutionBound X64AlignedPrefix X64GuardNumericBytes.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64SetupStoreBytes X64SetupTailBytes X64DecodeRM X64DecodeChecker
  X64DecodeCheckerPrefix X64SizedImage X64NumericDecode X64NumericExecution
  X64ExecutionBound X64AlignedPrefix X64GuardNumericBytes.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64StoreNumericBytes.

Definition InStores b p := 1675537+b <= U p < 1763459+b.
Definition Span b p (xs:list byte) :=
  forall i, (i < List.length xs)%nat -> InStores b (offset p i).
(** A failed access may have no successor. [Fixed] only rules out
    reachable Undefined nodes. [All] separately guarantees success. *)
Fixpoint Fixed (e:effect state) : Prop :=
  match e with
  | ExecAccess _ _ body | ReadAccess _ _ body | WriteAccess _ _ body => Fixed body
  | Undefined _ => False
  | _ => True
  end.

Fixpoint Paired b (n:nat) (Q:state -> Prop) (s:state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k =>
      InStores b (pc s) /\ numericExecute s = tailExecute b s /\
      Fixed (tailExecute b s) /\ All (Paired b k Q) (tailExecute b s)
  end.

Lemma paired_aligned b n Q s :
  Paired b n Q s -> Aligned (tailExecute b) (InStores b) n Q s.
Proof.
  revert s. induction n as [|n IH]; intros s Run.
  - exact Run.
  - destruct Run as [Here [Same [_ Tail]]].
    split; [exact Here|]. split; [exact Same|]. eapply All_mono; [exact IH|exact Tail].
Qed.

Lemma fixed_step (e:effect state) : Fixed e ->
  forall bits t rest, choose e bits = Some (t,rest) ->
    rest = bits /\ forall other, choose e other = Some (t,other).
Proof.
  induction e as [u| |a n body IH|a n body IH|a p body IH|
    m a n k IH|m a n v k IH|k IH]; cbn [Fixed choose].
  - intros _ bits t rest H. injection H as A B. subst t rest. split; [reflexivity|intro other; reflexivity].
  - intros _ bits t rest H; discriminate.
  - exact IH.
  - exact IH.
  - exact IH.
  - intros _ bits t rest H; discriminate.
  - intros _ bits t rest H; discriminate.
  - intro Impossible. contradiction.
Qed.

Theorem paired_prefix_bits b n Q s :
  Paired b n Q s -> forall k bits t rest,
    (k <= n)%nat -> drive (tailExecute b) k s bits = Some (t,rest) ->
    rest = bits /\ forall other, drive (tailExecute b) k s other = Some (t,other).
Proof.
  revert s. induction n as [|n IH]; intros s Path [|k] bits t rest Bound Run.
  - cbn [drive] in Run. injection Run as A B. subst t rest. split; [reflexivity|intro other; reflexivity].
  - lia.
  - cbn [drive] in Run. injection Run as A B. subst t rest. split; [reflexivity|intro other; reflexivity].
  - destruct Path as [_ [_ [Stable More]]].
    destruct (proj1 (choose_spec _ _) More bits) as (u & mid & Step & Tail).
    destruct (fixed_step _ Stable bits u mid Step) as [Same AllBits].
    subst mid. cbn [drive] in Run. rewrite Step in Run.
    destruct (IH u Tail k bits t rest ltac:(lia) Run) as [Unchanged Repeat].
    split; [exact Unchanged|]. intro other. cbn [drive]. rewrite (AllBits other). exact (Repeat other).
Qed.

Lemma span_split b p xs ys : Span b p (xs ++ ys) ->
  Span b p xs /\ Span b (offset p (List.length xs)) ys.
Proof.
  intros AllPC. split; intros i I.
  - apply AllPC. rewrite List.length_app. lia.
  - rewrite offset_add. apply AllPC. rewrite List.length_app. lia.
Qed.

Lemma span_first b p xs : Span b p xs -> (0 < List.length xs)%nat -> InStores b p.
Proof. intros At N. specialize (At O N). now rewrite offset_zero in At. Qed.

Lemma numeric_single symbols p xs op d :
  BytesAt (dmem d) p xs -> (List.length xs <= 15)%nat ->
  decodeAt symbols (targetName op) p xs = Some (op,List.length xs) ->
  numericExecute (State d p) = EffectAt symbols p (offset p (List.length xs)) op d.
Proof.
  intros Loaded Width Decode.
  destruct (current_prefix 15 _ _ _ Loaded Width) as [rest Window].
  pose proof (proj2 (decodeAt_prefix _ _ _ _ rest _ _ Decode)) as Extend.
  destruct (numeric_decoding _ _ _ _ _ _ Extend) as [Read Target].
  unfold numericExecute. cbn [machine pc].
  rewrite Window, Read, (erase_interp _ _ _ _ _ _ _ _ Target). reflexivity.
Qed.

Definition noLabels (_:string) := W 0.
Definition signed64 z := if z <? halfModulus then z else z - wordModulus.
Definition decodedLiteral lit :=
  match lit with
  | Lit64 _ _ _ _ _ _ _ _ => signed64 (literalZ lit)
  | Lit32 _ _ _ _ => literalZ lit
  end.

Lemma wide_word z : W (signed64 z) = W z.
Proof.
  unfold signed64. destruct (z <? halfModulus); [reflexivity|].
  apply U_injective. rewrite !U_W.
  replace (z - wordModulus) with (z + (-1) * wordModulus) by ring.
  rewrite Z.mod_add by (unfold wordModulus; discriminate). reflexivity.
Qed.

Lemma literal_word lit : W (decodedLiteral lit) = W (literalZ lit).
Proof. destruct lit; [apply wide_word|reflexivity]. Qed.

(** Relate the decoders at the list level. Avoid reducing comparisons
    on a nested Z expression containing eight symbolic UB projections. *)
Local Lemma unsigned_payload xs :
  unsignedLE (List.length xs) xs = Some (X64DeclineBytes.littleEndian (map UB xs)).
Proof.
  induction xs as [|a xs IH]; [reflexivity|].
  cbn [List.length unsignedLE X64DeclineBytes.littleEndian map].
  rewrite IH. reflexivity.
Qed.

Local Lemma signed_payload64 xs : List.length xs = 8%nat ->
  signedLE 8 xs = Some (signed64 (X64DeclineBytes.littleEndian (map UB xs))).
Proof.
  intro N. pose proof (unsigned_payload xs) as Read. rewrite N in Read.
  assert (Size : 2 ^ (8 * Z.of_nat 8) = wordModulus) by (vm_compute; reflexivity).
  assert (Half : wordModulus / 2 = halfModulus) by (vm_compute; reflexivity).
  unfold signedLE. rewrite Size.
  cbv beta iota zeta delta [Nat.eqb orb].
  rewrite Half, Read. reflexivity.
Qed.

Local Lemma signed_payload32 xs : List.length xs = 4%nat ->
  signedLE 4 xs = Some (signExtend32 (X64DeclineBytes.littleEndian (map UB xs))).
Proof.
  intro N. pose proof (unsigned_payload xs) as Read. rewrite N in Read.
  assert (Size : 2 ^ (8 * Z.of_nat 4) = 4294967296) by (vm_compute; reflexivity).
  assert (Half : 4294967296 / 2 = 2147483648) by (vm_compute; reflexivity).
  unfold signedLE. rewrite Size.
  cbv beta iota zeta delta [Nat.eqb orb].
  rewrite Half, Read. reflexivity.
Qed.

Local Lemma signed_payload8 a : signedLE 1 [a] = Some (signExtend8 (UB a)).
Proof.
  change (Some (signExtend8 (UB a + 256 * 0)) = Some (signExtend8 (UB a))).
  now rewrite Z.mul_0_r, Z.add_0_r.
Qed.

Local Opaque signedLE signed64 signExtend32 signExtend8 X64DeclineBytes.littleEndian.

Local Lemma load_wide p xs z : signedLE 8 xs = Some z ->
  decodeAt noLabels (targetName (loadOp z)) p (B 72 :: B 184 :: xs) =
    Some (loadOp z,10%nat).
Proof.
  intro Read.
  change (widen 2 (match signedLE 8 xs with
    | Some v => Some (loadOp v,8%nat) | None => None end) = Some (loadOp z,10%nat)).
  rewrite Read. reflexivity.
Qed.

Local Lemma load_narrow p xs z : signedLE 4 xs = Some z ->
  decodeAt noLabels (targetName (loadOp z)) p (B 72 :: B 199 :: B 192 :: xs) =
    Some (loadOp z,7%nat).
Proof.
  intro Read.
  change (widen 2 (match signedLE 4 xs with
    | Some v => Some (loadOp v,5%nat) | None => None end) = Some (loadOp z,7%nat)).
  rewrite Read. reflexivity.
Qed.

Lemma numeric_load p lit :
  decodeAt noLabels (targetName (loadOp (decodedLiteral lit))) p (literalBytes lit) =
    Some (loadOp (decodedLiteral lit),List.length (literalBytes lit)).
Proof.
  destruct lit as [a b c d e f g h|a b c d];
    cbn [decodedLiteral literalZ literalBytes List.length].
  - apply load_wide. apply signed_payload64. reflexivity.
  - apply load_narrow. apply signed_payload32. reflexivity.
Qed.

Local Lemma write_by_rm p xs r z n :
  decodeRM 73 xs = Some (r,Mem (Addr R8 None z),n) ->
  decodeAt noLabels (targetName (writeOp r z)) p (B 73 :: B 137 :: xs) =
    Some (writeOp r z,(2+n)%nat).
Proof.
  intro Dec.
  change (widen 2 (decodeMove 73 137 xs) = Some (writeOp r z,(2+n)%nat)).
  unfold decodeMove. rewrite Dec. reflexivity.
Qed.

Local Lemma write_rm8 src xs :
  decodeRM 73 (B (64 + sourceBits src) :: xs) =
    option_map (fun z => (sourceReg src,Mem (Addr R8 None z),2%nat)) (signedLE 1 xs).
Proof. destruct src; reflexivity. Qed.

Local Lemma write_rm32 src xs :
  decodeRM 73 (B (128 + sourceBits src) :: xs) =
    option_map (fun z => (sourceReg src,Mem (Addr R8 None z),5%nat)) (signedLE 4 xs).
Proof. destruct src; reflexivity. Qed.

Lemma numeric_write p src dx :
  let op := writeOp (sourceReg src) (dispZ dx) in
  decodeAt noLabels (targetName op) p (writeBytes src dx) =
    Some (op,List.length (writeBytes src dx)).
Proof.
  cbn zeta. destruct dx as [|a|a c d e]; cbn [writeBytes dispZ List.length].
  - apply write_by_rm with (n := 1%nat). destruct src; reflexivity.
  - apply write_by_rm with (n := 2%nat).
    rewrite write_rm8, signed_payload8. reflexivity.
  - apply write_by_rm with (n := 5%nat).
    rewrite write_rm32, (signed_payload32 [a;c;d;e] eq_refl). reflexivity.
Qed.

Local Transparent signedLE signed64 signExtend32 signExtend8 X64DeclineBytes.littleEndian.

Lemma load_effect p next lit d :
  EffectAt noLabels p next (loadOp (decodedLiteral lit)) d =
  EffectAt noLabels p next (loadOp (literalZ lit)) d.
Proof.
  unfold EffectAt, loadOp. cbn [interp readOp]. rewrite literal_word. reflexivity.
Qed.

Local Opaque numericExecute.
Lemma paired_store_step b n Q d p xs op :
  InStores b p ->
  BytesAt (dmem d) p xs -> (List.length xs <= 10)%nat ->
  (forall rest, decodeStore (xs ++ rest) = Some (op,List.length xs)) ->
  numericExecute (State d p) = EffectAt noLabels p (offset p (List.length xs)) op d ->
  Fixed (EffectAt noLabels p (offset p (List.length xs)) op d) ->
  All (Paired b n Q) (interp noLabels (offset p (List.length xs)) op d
    (fun t => Done (State t (offset p (List.length xs)))) (fun a t => Done (State t a))) ->
  Paired b (Datatypes.S n) Q (State d p).
Proof.
  intros Here Loaded Width Decode Numeric Stable Next.
  destruct (current_prefix 10 _ _ _ Loaded Width) as [rest Window].
  assert (Small : tailExecute b (State d p) = EffectAt noLabels p (offset p (List.length xs)) op d).
  { unfold tailExecute. cbn [machine pc]. unfold storeFetch. rewrite Window, Decode.
    unfold execute, storeExecutable. cbn [machine pc fetch]. unfold storeFetch.
    rewrite Window, Decode. reflexivity. }
  split; [exact Here|]. rewrite Small. exact (conj Numeric (conj Stable Next)).
Qed.

Lemma paired_load b n Q d p lit :
  Span b p (literalBytes lit) -> BytesAt (dmem d) p (literalBytes lit) ->
  Paired b n Q (State (setReg d RAX (W (literalZ lit))) (offset p (List.length (literalBytes lit)))) ->
  Paired b (Datatypes.S n) Q (State d p).
Proof.
  intros Range Loaded Next.
  eapply paired_store_step; [|exact Loaded| |exact (decode_load lit)| |exact I|].
  - eapply span_first; [exact Range|destruct lit; cbn [literalBytes List.length]; lia].
  - destruct lit; cbn [literalBytes List.length]; lia.
  - rewrite <- load_effect. eapply numeric_single; [exact Loaded| |exact (numeric_load p lit)].
    destruct lit; cbn [literalBytes List.length]; lia.
  - cbn [loadOp interp readOp]. rewrite writeReg64. exact Next.
Qed.

Lemma paired_add_base b n Q d p :
  Span b p addBaseBytes -> BytesAt (dmem d) p addBaseBytes ->
  Paired b n Q (State (addedBase d) (offset p (List.length addBaseBytes))) ->
  Paired b (Datatypes.S n) Q (State d p).
Proof.
  intros Range Loaded Next.
  eapply paired_store_step; [|exact Loaded| |exact decode_add_base| |exact I|].
  - eapply span_first; [exact Range|cbn [addBaseBytes List.length]; lia].
  - cbn [addBaseBytes List.length]. lia.
  - eapply numeric_single; [exact Loaded|cbn [addBaseBytes List.length]; lia|reflexivity].
  - cbn [addBaseOp interp readOp]. rewrite readReg64, readReg64, writeReg64. exact Next.
Qed.
End X64StoreNumericBytes.
