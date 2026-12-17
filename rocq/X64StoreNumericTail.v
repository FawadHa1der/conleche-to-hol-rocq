(** The final eighteen bytes at virtual offset 1763441. On these
    instructions storeFetch must miss. The fallback tail decoder and
    numericExecute perform the same two writes to registers and the
    same forward jump over the decline block. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupGuardBytes X64SetupStoreBytes X64SetupTailBytes X64DecodeChecker
  X64SizedImage X64NumericExecution X64AlignedPrefix X64GuardNumericBytes
  X64StoreNumericBytes AguaLAbiLayout AguaLAbiTail.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64SetupGuardBytes X64SetupStoreBytes X64SetupTailBytes X64DecodeChecker
  X64SizedImage X64NumericExecution X64AlignedPrefix X64GuardNumericBytes
  X64StoreNumericBytes AguaLAbiLayout AguaLAbiTail.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64StoreNumericTail.
Local Opaque numericExecute abiFuelM.

Lemma paired_tail_step b n Q d p xs op :
  InStores b p ->
  BytesAt (dmem d) p xs -> (List.length xs <= 10)%nat ->
  (forall rest, decodeStore (xs ++ rest) = None) ->
  (forall rest, decodeTail b p (xs ++ rest) = Some (op,List.length xs)) ->
  decodeAt (tailLabels b) (targetName op) p xs = Some (op,List.length xs) ->
  Fixed (EffectAt (tailLabels b) p (offset p (List.length xs)) op d) ->
  All (Paired b n Q) (interp (tailLabels b) (offset p (List.length xs)) op d
    (fun t => Done (State t (offset p (List.length xs)))) (fun a t => Done (State t a))) ->
  Paired b (Datatypes.S n) Q (State d p).
Proof.
  intros Here Loaded Width Miss Decode Full Stable Next.
  destruct (current_prefix 10 _ _ _ Loaded Width) as [rest Window].
  assert (Small : tailExecute b (State d p) =
    EffectAt (tailLabels b) p (offset p (List.length xs)) op d).
  { unfold tailExecute. cbn [machine pc].
    unfold storeFetch. rewrite Window, Miss.
    unfold execute, tailExecutable. cbn [fetch machine pc].
    unfold tailFetch. rewrite Window, Decode. reflexivity. }
  split; [exact Here|]. rewrite Small. split; [|exact (conj Stable Next)].
  exact (numeric_single (tailLabels b) p xs op d Loaded ltac:(lia) Full).
Qed.

Lemma tail_position b i : GuardFits b -> (i < 18)%nat ->
  InStores b (offset (tailPC b) i).
Proof.
  intros [Lo Hi] I. unfold InStores. rewrite tail_offset, U_W, Z.mod_small by lia. lia.
Qed.

Lemma numeric_jump b :
  decodeAt (tailLabels b) (targetName (Jump "ca_enter"))
    (offset (tailPC b) 13) jumpBytes = Some (Jump "ca_enter",List.length jumpBytes).
Proof.
  change ((if eqb (add (offset (offset (tailPC b) 13) 5) (W 15)) (enterPC b)
    then Some (Jump "ca_enter",5%nat) else None) = Some (Jump "ca_enter",5%nat)).
  rewrite offset_add, tail_offset.
  change ((if eqb (W (U (W (b + 1763441 + 18)) + 15)) (enterPC b)
    then Some (Jump "ca_enter",5%nat) else None) = Some (Jump "ca_enter",5%nat)).
  rewrite U_W, W_add_mod.
  replace (b + 1763441 + 18 + 15) with (b + 1763474) by lia.
  unfold enterPC. now rewrite eqb_refl.
Qed.

Theorem paired_tail b d (Q:state -> Prop) :
  GuardFits b -> BytesAt (dmem d) (tailPC b) tailBytes ->
  Q (State (setupEnterState d) (enterPC b)) ->
  Paired b 3 Q (State d (tailPC b)).
Proof.
  intros Fits Loaded Next. unfold tailBytes in Loaded.
  destruct (bytes_split _ _ _ _ Loaded) as [Move Rest].
  destruct (bytes_split _ _ _ _ Rest) as [Fuel JumpBytes].
  cbn [moveBytes fuelBytes List.length] in Fuel, JumpBytes.
  rewrite offset_add in JumpBytes.
  pose proof (tail_position b O Fits ltac:(lia)) as First. rewrite offset_zero in First.
  eapply paired_tail_step with (xs := moveBytes) (op := Mov64 (Reg RDI) (RM (Reg R8)));
    [exact First|exact Move|cbn [moveBytes List.length]; lia|
      intros; reflexivity|intros; reflexivity|reflexivity|exact I|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply paired_tail_step with (xs := fuelBytes) (op := Mov64 (Reg RSI) (Imm 4611686018427387902));
    [exact (tail_position b 3 Fits ltac:(lia))|exact Fuel|cbn [fuelBytes List.length]; lia|
      intros; reflexivity|intros; reflexivity|reflexivity|exact I|].
  cbn [interp readOp]. rewrite writeReg64, fuel_value. cbn [All].
  rewrite offset_add.
  change (Paired b 1 Q (State (setupEnterState d) (offset (tailPC b) 13))).
  eapply paired_tail_step with (xs := jumpBytes) (op := Jump "ca_enter");
    [exact (tail_position b 13 Fits ltac:(lia))|exact JumpBytes|cbn [jumpBytes List.length]; lia|
      intros; reflexivity|exact (decode_jump b)|exact (numeric_jump b)|exact I|].
  cbn [interp]. exact Next.
Qed.
End X64StoreNumericTail.
