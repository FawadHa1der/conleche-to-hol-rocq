From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64InternNanonBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric
  X64CheckAPinBytes X64RomNamesBytes X64RomNameBytes X64RomChildBytes AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckerCallBytes X64CheckModeBytes X64InternNanonBytes
  X64DecodeChecker X64DecodeCheckerPrefix X64SizedImage X64NumericDecode
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric
  X64CheckAPinBytes X64RomNamesBytes X64RomNameBytes AguaLCompilerLeaf.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomBlock.

(** Blocks use offsets within rom_name. Decode the indicated subrange
    from the current memory, including relative branch targets.
    A block may include rows skipped by a taken branch. *)
Record Block := MkBlock { firstPC : nat; octets : list Z }.
Definition inside c i := (firstPC c <= i < firstPC c + List.length (octets c))%nat.
Definition BlockImage c b m :=
  BytesAt m (romNameOffset b (firstPC c)) (map B (octets c)).
Definition blockPiece c i width :=
  firstn width (skipn (i - firstPC c)%nat (map B (octets c))).
Definition BlockRow c b i width target op :=
  Nat.leb (firstPC c) i = true /\ List.length (blockPiece c i width) = width /\
  (width <= 15)%nat /\
  decodeAt (fun _ => target) (targetName op) (romNameOffset b i)
    (blockPiece c i width) = Some (op,width).

Lemma block_frame {c b m m'} : BlockImage c b m ->
    (forall i, inside c i -> m' (romNameOffset b i) = m (romNameOffset b i)) ->
    BlockImage c b m'.
Proof.
  intros Image Keep i x Cell.
  assert (I : (i < List.length (map B (octets c)))%nat).
  { apply nth_error_Some. rewrite Cell. discriminate. }
  rewrite List.map_length in I.
  specialize (Image i x Cell).
  unfold romNameOffset in Image |- *. rewrite offset_add in Image |- *.
  exact (eq_trans (Keep (firstPC c+i)%nat ltac:(unfold inside; lia)) Image).
Qed.

Lemma block_step {c b i width target op n Q} d :
  BlockRow c b i width target op -> BlockImage c b (dmem d) ->
  All (resume n Q)
    (interp (fun _ => target) (romNameOffset b (i+width)) op d
      (fun t => Done (State t (romNameOffset b (i+width))))
      (fun a t => Done (State t a))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros [Start [Size [Width Dec]]] Image Next.
  apply Nat.leb_le in Start.
  assert (Bytes : BytesAt (dmem d) (romNameOffset b i) (blockPiece c i width)).
  { unfold BlockImage in Image. unfold blockPiece.
    pose proof (subpiece_loaded _ _ _ (i-firstPC c) width Image) as Read.
    unfold romNameOffset in Read. rewrite offset_add in Read.
    replace (firstPC c+(i-firstPC c))%nat with i in Read by lia. exact Read. }
  destruct (current_prefix 15 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  pose proof (proj2 (decodeAt_prefix _ _ _ _ rest _ _ Dec)) as Extend.
  destruct (numeric_decoding _ _ _ _ _ _ Extend) as [Read Target].
  change (All (resume n Q) (numericExecute (State d (romNameOffset b i)))).
  unfold numericExecute. cbn [machine pc].
  rewrite Window, Read, (erase_interp _ _ _ _ _ _ _ _ Target).
  assert (Addr : offset (romNameOffset b i) width = romNameOffset b (i+width)).
  { unfold romNameOffset. apply offset_add. }
  rewrite Addr. exact Next.
Qed.

Ltac row_shape :=
  split; [reflexivity|]; split; [reflexivity|]; split; [lia|].
Ltac row_literal := row_shape; reflexivity.
Ltac row_relative displacementZ :=
  match goal with
  | |- BlockRow _ ?b ?i ?width ?target ?op =>
      row_shape;
      change ((if X64Words.eqb (add (offset (romNameOffset b i) width) (W displacementZ)) target
               then Some (op,width) else None) = Some (op,width));
      let Hit := fresh "Hit" in
      assert (Hit : add (offset (romNameOffset b i) width) (W displacementZ) = target)
        by (rewrite X64RomChildBytes.displacement;
            first [rewrite rom_name_address | unfold pinErrorPC]; f_equal; lia);
      rewrite Hit, X64Words.eqb_refl; reflexivity
  end.

End X64RomBlock.
