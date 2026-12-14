(** Check one parsed assembly chunk against its linked instruction bytes.
    The finite test takes a compact local target table. Soundness needs
    agreement only at names used by this block. The byte decoder checks
    the actual opcode and operands even for aliased branch destinations. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Parse X64SetupStoreBytes
  X64SizedHost X64DecodeChecker X64SizedImage.
Import ListNotations X64Words X64 X64Memory X64Parse X64SetupStoreBytes
  X64SizedHost X64DecodeChecker X64SizedImage.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ImageBlock.

Definition address_dec : forall a b : address, {a=b}+{a<>b}.
Proof. repeat first [apply reg_eq_dec | apply Z.eq_dec | decide equality]. Defined.
Definition rm_dec : forall a b : rm, {a=b}+{a<>b}.
Proof. decide equality; [apply reg_eq_dec|apply address_dec]. Defined.
Definition operand_dec : forall a b : operand, {a=b}+{a<>b}.
Proof. decide equality; [apply rm_dec|apply Z.eq_dec]. Defined.
Definition instruction_dec : forall a b : instruction, {a=b}+{a<>b}.
Proof.
  repeat first [apply String.string_dec | apply reg_eq_dec | apply Z.eq_dec |
    apply operand_dec | apply rm_dec | apply address_dec | decide equality].
Defined.

Definition blockLayout (ds : list directive) (rows : list (list byte)) :=
  combine ds (map (@List.length byte) rows).
Definition validRow (symbols : string -> word) p d bs :=
  let n := List.length bs in
  match d with
  | Label _ => Nat.eqb n 0
  | Instruction op =>
    (Nat.leb 1 n && Nat.leb n 15) &&
    match decodeAt symbols (targetName op) p bs with
    | Some (actual,width) => if instruction_dec actual op then Nat.eqb width n else false
    | None => false
    end
  end.
Fixpoint validBlock symbols start (ds : list directive) (rows : list (list byte)) : bool :=
  match ds,rows with
  | [], [] => true
  | d::rest, bs::more =>
    validRow symbols (W start) d bs &&
    validBlock symbols (start + Z.of_nat (List.length bs)) rest more
  | _, _ => false
  end.

Definition TargetAgreement (local global : string -> word) (ds : list directive) :=
  forall op, In (Instruction op) ds -> local (targetName op) = global (targetName op).

Lemma decode_symbols local global name p bytes :
  local name = global name ->
  decodeAt local name p bytes = decodeAt global name p bytes.
Proof.
  intro Same. unfold decodeAt, relativeCond, relative. now rewrite Same.
Qed.

Lemma valid_row_sound local global image start d bs :
  validRow local (W start) d bs = true ->
  TargetAgreement local global [d] ->
  BytesAt image (W start) bs ->
  validWidth (d,List.length bs) /\
  DecodedRows global image start [(d,List.length bs)].
Proof.
  intros Checked Agree At. destruct d as [label|op].
  - split; [exact (proj1 (Nat.eqb_eq _ _) Checked)|].
    intros [|[|k]] op n H; discriminate.
  - unfold validRow in Checked. apply andb_true_iff in Checked as [Range Decoded].
    apply andb_true_iff in Range as [Lo Hi]. split.
    + split; now apply Nat.leb_le.
    + destruct (decodeAt local (targetName op) (W start) bs) as [[i n]|] eqn:Read;
        [|discriminate].
      destruct (instruction_dec i op) as [Equal|]; [|discriminate].
      apply Nat.eqb_eq in Decoded. subst i n.
      intros [|[|k]] ins width H; try discriminate.
      injection H as I Width. subst ins width.
      exists bs. unfold sizedPC. cbn [sizeBefore]. rewrite Z.add_0_r.
      split; [reflexivity|]. split; [exact At|].
      rewrite <- (decode_symbols local global (targetName op) (W start) bs
        (Agree op (or_introl eq_refl))). exact Read.
Qed.

Lemma block_advance start n :
  offset (W start) n = W (start + Z.of_nat n).
Proof. unfold offset. rewrite U_W. apply W_add_mod. Qed.

Theorem valid_block_sound local global image start ds rows :
  validBlock local start ds rows = true ->
  TargetAgreement local global ds ->
  BytesAt image (W start) (List.concat rows) ->
  let layout := blockLayout ds rows in
  sizedCode layout = ds /\ Forall validWidth layout /\
    DecodedRows global image start layout.
Proof.
  revert start rows. induction ds as [|d rest IH]; intros start [|bs more] Check Agree Loaded;
    try discriminate.
  - split; [reflexivity|]. split; [constructor|]. intros [|k] op n H; discriminate.
  - cbn [validBlock] in Check. apply andb_true_iff in Check as [First Later].
    cbn [List.concat] in Loaded.
    destruct (bytes_split image (W start) bs (List.concat more) Loaded) as [Head Tail].
    rewrite block_advance in Tail.
    assert (One : TargetAgreement local global [d]).
    { intros op [E|F]; [apply Agree; left; exact E|contradiction]. }
    destruct (valid_row_sound local global image start d bs First One Head) as [Range Single].
    destruct (IH _ _ Later (fun op Member => Agree op (or_intror Member)) Tail)
      as [Code [Widths Rows]].
    change (sizedCode ((d,List.length bs)::blockLayout rest more) = d::rest /\
      Forall validWidth ((d,List.length bs)::blockLayout rest more) /\
      DecodedRows global image start ((d,List.length bs)::blockLayout rest more)).
    split.
    + change (d :: sizedCode (blockLayout rest more) = d :: rest). now rewrite Code.
    + split; [now constructor|].
      apply (decoded_rows_app global image start [(d,List.length bs)] _ Single).
      cbn [totalBytes]. rewrite Z.add_0_r. exact Rows.
Qed.

End X64ImageBlock.
Print Assumptions X64ImageBlock.valid_block_sound.
