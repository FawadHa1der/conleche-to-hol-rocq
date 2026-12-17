(** A compiler Host for the rebased, indexed text of the actual checker.
    Address witnesses are read from the linked definitions checked by the
    existing 453-block certificate, independently of the CALL decoder. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64SizedHost
  X64LoadedExecution X64DecodeChecker X64SizedImage X64TextImage X64LinkedBlocks
  X64LinkSegments X64RebaseImage X64CheckerLink X64Artifact AguaLImageDriver
  AguaLCheckerImage.
Import X64Words X64 X64Parse X64Layout X64SizedHost X64LoadedExecution
  X64DecodeChecker X64SizedImage X64TextImage X64LinkedBlocks X64LinkSegments
  X64RebaseImage AguaLImageDriver AguaLCheckerImage.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64InternalImage.

Definition checkerImage b := textImage (1500476 + b) checkerText.
Definition checkerLabel b := sizedLabels (1500476 + b) checkerProgram.

Theorem checker_host b :
  0 <= b -> 2633170 + b < wordModulus ->
  exists h : Host (code checkerFile),
    labels (hostExecutable h) = checkerLabel b /\
    ImageEncoding (checkerImage b) (checkerDecode (hostExecutable h)) (hostExecutable h).
Proof.
  intros Low High.
  destruct checker_linked as [Chunks [t [Index Checked]] Lo Hi].
  assert (ShiftLo : 0 <= 1500476 + b) by lia.
  assert (ShiftHi : 1500476 + b + Z.of_nat (List.length (imageBytes checkerBlocks)) <
      wordModulus).
  { rewrite (Z.add_comm 1500476 b), <- Z.add_assoc, (proj2 checker_index). lia. }
  destruct (rebase_image 1500476 b checkerBlocks t Index Checked Lo Hi ShiftLo ShiftHi)
    as [Layout [Code Rows]].
  rewrite Chunks in Code.
  exists (programHost (code checkerFile) (1500476 + b) checkerProgram Layout Code).
  split; [reflexivity|].
  exact (sized_image_encoding (1500476 + b) checkerProgram Layout (checkerImage b) Rows).
Qed.

Lemma indexed_pc name delta b :
  hasOffset checkerDefinitions name delta = true ->
  W (1500476 + delta) <> W (-1) ->
  checkerLabel b name = W (b + (1500476 + delta)).
Proof.
  intros Present Valid. unfold checkerLabel. rewrite (Z.add_comm b).
  exact (rebase_label 1500476 checkerProgram name (1500476 + delta) b
    (X64LinkSegments.segment_label _ _ _ _ _ name delta checker_segment
      (proj1 checker_index) Present) Valid).
Qed.

Lemma error_pc b : checkerLabel b "ca_error" = W (b + 1763547).
Proof.
  refine (indexed_pc "ca_error" 263071 b _ _).
  - vm_compute. reflexivity.
  - intro Eq. apply (f_equal U) in Eq. rewrite !U_W in Eq. discriminate.
Qed.

Lemma abort_pc b : checkerLabel b "ca_abort" = W (b + 1763554).
Proof.
  refine (indexed_pc "ca_abort" 263078 b _ _).
  - vm_compute. reflexivity.
  - intro Eq. apply (f_equal U) in Eq. rewrite !U_W in Eq. discriminate.
Qed.

Lemma exhausted_pc b : checkerLabel b "ca_exhausted" = W (b + 1763538).
Proof.
  refine (indexed_pc "ca_exhausted" 263062 b _ _).
  - vm_compute. reflexivity.
  - intro Eq. apply (f_equal U) in Eq. rewrite !U_W in Eq. discriminate.
Qed.

Lemma nstr_pc b : checkerLabel b "ca_f_intern_nstr" = W (b + 2123443).
Proof.
  refine (indexed_pc "ca_f_intern_nstr" 622967 b _ _).
  - vm_compute. reflexivity.
  - intro Eq. apply (f_equal U) in Eq. rewrite !U_W in Eq. discriminate.
Qed.
End X64InternalImage.
Print Assumptions X64InternalImage.checker_host.
Print Assumptions X64InternalImage.nstr_pc.
Print Assumptions X64InternalImage.error_pc.
Print Assumptions X64InternalImage.abort_pc.
Print Assumptions X64InternalImage.exhausted_pc.
