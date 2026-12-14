(** The global agreement test computes over a single label index.
    Each direct branch needs a present label with the exact linked PC.
    Nonbranches consult only the empty name, which supplies no operand. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64SetupStoreBytes
  X64SizedHost X64SizedImage X64ImageBlock X64LinkedBlocks
  X64LabelIndex X64IndexedSymbols.
Import ListNotations X64Words X64 X64Parse X64SetupStoreBytes
  X64SizedHost X64SizedImage X64ImageBlock X64LinkedBlocks
  X64LabelIndex X64IndexedSymbols.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64IndexedBlocks.

Definition targetExists (t : table) op :=
  match op with
  | Jump name | JumpIf _ name | Call name =>
    match get name t with Some _ => true | None => false end
  | _ => true
  end.
Definition targetOK start (t : table) (symbols : string -> word) d :=
  match d with
  | Label _ => true
  | Instruction op =>
      targetExists t op &&
      eqb (symbols (targetName op)) (indexedLabels start t (targetName op))
  end.
Definition targetsOK start t b :=
  forallb (targetOK start t (localTargets b)) (sourceBlock b).

Lemma checked_targets start xs t b :
  build (entries 0 xs) = Some t -> targetsOK start t b = true ->
  TargetAgreement (localTargets b) (sizedLabels start xs) (sourceBlock b).
Proof.
  intros Index All op Member.
  unfold targetsOK in All. apply forallb_forall with (x := Instruction op) in All; [|exact Member].
  cbn [targetOK] in All. apply andb_true_iff in All as [_ Same].
  rewrite <- (proj2 (index_agrees _ _ Index) start (targetName op)).
  now apply eqb_spec.
Qed.

(** Each leaf checks at its own address but resolves labels relative to
    the beginning of the whole program. *)
Inductive VerifiedBlocks (start : Z) (t : table) : Z -> list block -> Prop :=
| verified_nil : forall pos, VerifiedBlocks start t pos []
| verified_cons : forall pos b rest,
    validBlock (localTargets b) pos (sourceBlock b) (encodings b) = true ->
    targetsOK start t b = true ->
    VerifiedBlocks start t (pos + Z.of_nat (List.length (blockBytes b))) rest ->
    VerifiedBlocks start t pos (b::rest).

Lemma indexed_blocks start xs t pos bs :
  build (entries 0 xs) = Some t ->
  VerifiedBlocks start t pos bs -> Checked (sizedLabels start xs) pos bs.
Proof.
  intros Index Blocks. induction Blocks as [pos|pos b rest Valid Targets Rest IH].
  - constructor.
  - constructor; [exact Valid|exact (checked_targets _ _ _ _ Index Targets)|exact IH].
Qed.

Theorem indexed_program start bs t image :
  build (entries 0 (sizedProgram bs)) = Some t ->
  VerifiedBlocks start t start bs ->
  BytesAt image (W start) (imageBytes bs) ->
  0 <= start -> start + Z.of_nat (List.length (imageBytes bs)) < wordModulus ->
  SizedLayout start (sizedProgram bs) /\
  sizedCode (sizedProgram bs) = code (joinsFile (map parsedChunk bs)) /\
  DecodedRows (sizedLabels start (sizedProgram bs)) image start (sizedProgram bs).
Proof.
  intros Index Blocks Loaded Lo Hi.
  exact (checked_program start bs image (indexed_blocks _ _ _ _ _ Index Blocks)
    Loaded (proj1 (index_agrees _ _ Index)) Lo Hi).
Qed.

End X64IndexedBlocks.
Print Assumptions X64IndexedBlocks.indexed_program.
