(** Exact slot counts for the source prediction, including declarations
    that install no constants and blocks with several constructor groups. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax BlockParts SourcePins SourceInstallSkel
  AguaLPendingSourceRank.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingSourceWidth.
Import SourceInstallSkel AguaLPendingSourceRank.
Local Opaque SourcePins.basisPinHit InductiveBlocks.blockParts Name_eqb.

Definition basis_width kind :=
  match kind with
  | BasisEq => 3 | BasisNat => 4 | BasisEmpty => 2
  | BasisFalse => 2 | BasisQuot => 5
  end.

Definition shape_width sh :=
  InductiveBlocks.blockK sh + InductiveBlocks.numCtors sh +
  List.length (InductiveBlocks.bs_recs sh).

Definition width d :=
  match d with
  | DeclDefn _ _ _ | DeclThm _ _ | DeclOpaque _ _ => 1
  | DeclAxiom cv =>
      if Name_eqb (cv_name cv) sorryAxName || Name_eqb (cv_name cv) quotSoundName
      then 0 else 1
  | DeclBasis kind => basis_width kind
  | DeclQuot kind _ => match kind with QType => 5 | _ => 0 end
  | DeclInd block np =>
      match SourcePins.basisPinHit block with
      | Some kind => basis_width kind
      | None =>
          match InductiveBlocks.blockParts np block with
          | Some p => shape_width (InductiveBlocks.toBlockShape p)
          | None => 0
          end
      end
  end.

Lemma inds ms : forall sk,
  List.length (blockIndSkels ms sk) = List.length sk + List.length ms.
Proof.
  induction ms as [|m ms IH]; intro sk; cbn [blockIndSkels List.length].
  - lia.
  - rewrite IH. cbn [List.length]. lia.
Qed.

Lemma group np cs : forall sk,
  List.length (sumCtorSkels np cs sk) = List.length sk + List.length cs.
Proof.
  unfold sumCtorSkels.
  induction cs as [|c cs IH]; intro sk; cbn [fold_left List.length].
  - lia.
  - rewrite IH. cbn [List.length]. lia.
Qed.

Lemma ctors np ms : forall sk,
  List.length (blockCtorSkels np ms sk) = List.length sk + InductiveBlocks.numCtorsOf ms.
Proof.
  induction ms as [|m ms IH]; intro sk; cbn [blockCtorSkels InductiveBlocks.numCtorsOf].
  - lia.
  - rewrite IH, group, length_map. lia.
Qed.

Lemma recs sh rs : forall i sk,
  List.length (blockRecSkels sh i rs sk) = List.length sk + List.length rs.
Proof.
  induction rs as [|r rs IH]; intros i sk; cbn [blockRecSkels List.length].
  - lia.
  - rewrite IH. cbn [List.length]. lia.
Qed.

Lemma shape sh : List.length (shapeSkels sh []) = shape_width sh.
Proof.
  unfold shapeSkels, shape_width, InductiveBlocks.blockK, InductiveBlocks.numCtors.
  rewrite recs, ctors, inds. reflexivity.
Qed.

Lemma basis kind : List.length (basisSkels kind []) = basis_width kind.
Proof. destruct kind; reflexivity. Qed.

Theorem predicted d : List.length (predictSlots d) = width d.
Proof.
  unfold predictSlots. rewrite length_rev, length_map.
  destruct d as [cv|cv value hint|cv value|cv value|kind|block np|kind cv];
    cbn [declCSkels width].
  - destruct (Name_eqb (cv_name cv) sorryAxName || Name_eqb (cv_name cv) quotSoundName);
      reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - apply basis.
  - destruct (SourcePins.basisPinHit block); [apply basis|].
    unfold indDeclSkels, blockSkels. destruct (InductiveBlocks.blockParts np block);
      [apply shape|reflexivity].
  - destruct kind; reflexivity.
Qed.

Theorem pinned_block block np kind :
  SourcePins.basisPinHit block = Some kind ->
  width (DeclInd block np) = List.length block.
Proof.
  intro Hit. cbn [width]. rewrite Hit.
  destruct (SourcePins.basis_hit _ _ Hit) as [_ [Names _]].
  apply (f_equal (@List.length Name)) in Names. rewrite !length_map in Names.
  rewrite <- Names. destruct kind; reflexivity.
Qed.

Theorem advance ds i d :
  nth_error ds i = Some d -> rank ds (S i) = rank ds i + width d.
Proof.
  intro Here. rewrite (rank_step ds i d Here), predicted. reflexivity.
Qed.

End AguaLPendingSourceWidth.
Print Assumptions
  AguaLPendingSourceWidth.predicted
  AguaLPendingSourceWidth.pinned_block
  AguaLPendingSourceWidth.advance.
