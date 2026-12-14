(** Connect individually decoded instructions to the static host. Rows
    compose by adding actual byte lengths, including zero-width labels.
    The symbol used by a branch comes from the same source instruction
    whose decoding is checked, even if names share a target address. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Parse X64Layout X64SetupStoreBytes
  X64SizedHost X64LoadedExecution X64DecodeChecker X64DecodeCheckerPrefix.
Import ListNotations X64Words X64 X64Memory X64Parse X64Layout X64SetupStoreBytes
  X64SizedHost X64LoadedExecution X64DecodeChecker X64DecodeCheckerPrefix.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64SizedImage.

Definition targetName op : string :=
  match op with
  | Jump name | Call name | JumpIf _ name => name
  | _ => EmptyString
  end.

Definition DecodedRow (symbols : string -> word) (image : memory) p op n :=
  exists bytes, List.length bytes = n /\ BytesAt image p bytes /\
    decodeAt symbols (targetName op) p bytes = Some (op,n).

Definition DecodedRows symbols image start (xs : list sizedDirective) :=
  forall k op n, nth_error xs k = Some (Instruction op,n) ->
    DecodedRow symbols image (sizedPC start xs k) op n.

Lemma decoded_rows_app symbols image start xs ys :
  DecodedRows symbols image start xs ->
  DecodedRows symbols image (start + totalBytes xs) ys ->
  DecodedRows symbols image start (xs ++ ys).
Proof.
  intros Left Right k op n At.
  destruct (Nat.lt_ge_cases k (List.length xs)) as [First|Later].
  - rewrite nth_error_app1 in At by exact First.
    unfold sizedPC. rewrite size_before_app_left by lia. exact (Left k op n At).
  - rewrite nth_error_app2 in At by exact Later.
    specialize (Right _ _ _ At).
    replace k with (List.length xs + (k - List.length xs))%nat by lia.
    unfold sizedPC. rewrite size_before_app_right, Z.add_assoc. exact Right.
Qed.

Lemma decoded_fetch image e p op next n :
  fetch e p = Some (op,next) -> next = offset p n ->
  (1 <= n <= 15)%nat ->
  DecodedRow (labels e) image p op n ->
  Encoded image (checkerDecode e) p op next.
Proof.
  intros Hit Succ Width [bytes [Length [Loaded Exact]]].
  assert (Name : transferName e p = targetName op).
  { unfold transferName. rewrite Hit. destruct op; reflexivity. }
  exists bytes. rewrite Length. split; [exact Width|]. split; [exact Loaded|].
  split; [exact Succ|]. intro suffix. unfold checkerDecode. rewrite Name.
  exact (proj2 (decodeAt_prefix (labels e) (targetName op) p bytes suffix op n Exact)).
Qed.

Theorem sized_image_encoding start xs (H : SizedLayout start xs) image :
  DecodedRows (sizedLabels start xs) image start xs ->
  ImageEncoding image (checkerDecode (sizedExecutable start xs)) (sizedExecutable start xs).
Proof.
  intros Rows p op next Hit.
  destruct (sized_fetch_witness start xs H p op next Hit)
    as [k [n [At [Width [Located Succ]]]]].
  eapply decoded_fetch; [exact Hit|exact Succ|exact Width|].
  rewrite Located. exact (Rows k op n At).
Qed.

End X64SizedImage.
Print Assumptions X64SizedImage.decoded_rows_app.
Print Assumptions X64SizedImage.sized_image_encoding.
