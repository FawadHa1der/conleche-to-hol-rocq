(** The four slices used in the mapping proof can occur together. Every
    other file byte is arbitrary. Overlaying these slices on any file
    that already has them preserves every byte, without function extensionality. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CheckerELFBytes X64ELFMapping.
Import X64Words X64CheckerELFBytes X64ELFMapping.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ELFContent.

Definition putSlice start (xs : list byte) (previous : Z -> byte) (p : Z) :=
  if p <? start then previous p else
    match nth_error xs (Z.to_nat (p - start)) with
    | Some x => x
    | None => previous p
    end.

Lemma put_hit start xs previous i x : nth_error xs i = Some x ->
  putSlice start xs previous (start + Z.of_nat i) = x.
Proof.
  intro Read. unfold putSlice.
  rewrite (proj2 (Z.ltb_ge (start + Z.of_nat i) start) ltac:(lia)).
  replace (start + Z.of_nat i - start) with (Z.of_nat i) by lia.
  now rewrite Nat2Z.id, Read.
Qed.

Lemma put_before start xs previous p : p < start ->
  putSlice start xs previous p = previous p.
Proof. intro Before. unfold putSlice. now rewrite (proj2 (Z.ltb_lt _ _) Before). Qed.

Lemma put_after start xs previous p : start + Z.of_nat (List.length xs) <= p ->
  putSlice start xs previous p = previous p.
Proof.
  intro After. unfold putSlice. destruct (p <? start); [reflexivity|].
  rewrite (proj2 (nth_error_None xs (Z.to_nat (p - start))) ltac:(lia)). reflexivity.
Qed.

Definition checkerFileBytes (other : Z -> byte) text :=
  File 2711704
    (putSlice 2629568 dynamic
      (putSlice 1496380 text
        (putSlice 1984 relas (putSlice 0 header other)))).

Lemma header_length : Z.of_nat (List.length header) = 680.
Proof. vm_compute; reflexivity. Qed.
Lemma dynamic_length : Z.of_nat (List.length dynamic) = 416.
Proof. vm_compute; reflexivity. Qed.
Lemma relas_length : Z.of_nat (List.length relas) = 840.
Proof. vm_compute; reflexivity. Qed.
Local Opaque dynamic header relas.

Theorem checker_slices other text : Z.of_nat (List.length text) = 1132694 ->
  CheckerFile (checkerFileBytes other text) text.
Proof.
  intro Size. constructor; [reflexivity| | | | ];
    unfold FileAt, checkerFileBytes; cbn [extent octet].
  - rewrite header_length. split; [lia|]. split; [lia|]. intros i x Hit.
    assert (Bound : (i < List.length header)%nat).
    { apply nth_error_Some. rewrite Hit. discriminate. }
    pose proof header_length.
    rewrite put_before by lia. rewrite put_before by lia. rewrite put_before by lia.
    now apply put_hit.
  - rewrite dynamic_length. split; [lia|]. split; [lia|]. intros i x Hit.
    now apply put_hit.
  - rewrite relas_length. split; [lia|]. split; [lia|]. intros i x Hit.
    assert (Bound : (i < List.length relas)%nat).
    { apply nth_error_Some. rewrite Hit. discriminate. }
    pose proof relas_length.
    rewrite put_before by lia. rewrite put_before by lia. now apply put_hit.
  - rewrite Size. split; [lia|]. split; [lia|]. intros i x Hit.
    assert (Bound : (i < List.length text)%nat).
    { apply nth_error_Some. rewrite Hit. discriminate. }
    rewrite put_before by lia. now apply put_hit.
Qed.

Lemma unchanged f pos xs previous p :
  FileAt f pos xs -> previous p = octet f p -> putSlice pos xs previous p = octet f p.
Proof.
  intros [_ [_ Read]] Before. unfold putSlice.
  destruct (p <? pos) eqn:Test; [exact Before|].
  destruct (nth_error xs (Z.to_nat (p - pos))) as [x|] eqn:Hit; [|exact Before].
  apply Z.ltb_ge in Test. specialize (Read _ _ Hit).
  rewrite Z2Nat.id in Read by lia. replace (pos + (p - pos)) with p in Read by lia.
  symmetry. exact Read.
Qed.

Theorem checker_bytes_unchanged f text p :
  CheckerFile f text -> octet (checkerFileBytes (octet f) text) p = octet f p.
Proof.
  intros [_ Head Dyn Rels Code]. unfold checkerFileBytes. cbn [octet].
  apply unchanged; [exact Dyn|]. apply unchanged; [exact Code|].
  apply unchanged; [exact Rels|]. apply unchanged; [exact Head|reflexivity].
Qed.

End X64ELFContent.
Print Assumptions X64ELFContent.checker_slices.
Print Assumptions X64ELFContent.checker_bytes_unchanged.
