(** Actual list append preserves all existing node/metadata observations.
    This is the finite-table premise used by graph extension, proved here
    directly for the same push operation used by the intern refinements. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaLArenaTable AguaLArenaColumns.
Import AguaLArenaTable AguaLArenaColumns.
Unset Implicit Arguments.
Module AguaLArenaLevelTableExtension.
Definition TableRowsExtend A I D fallback (before after:table A I D) := forall i a,
  nth_error (nodes before) i=Some a ->
  nth_error (nodes after) i=Some a /\
  derivedAt A I D fallback after i=derivedAt A I D fallback before i.
Theorem table_rows_extend_refl A I D fallback tb : TableRowsExtend A I D fallback tb tb.
Proof. intros i a At; split; [exact At|reflexivity]. Qed.
Theorem table_rows_extend_push A I D fallback tb eq key dd handle :
  List.length (derived tb)=List.length (nodes tb) ->
  TableRowsExtend A I D fallback tb (push eq tb key dd handle).
Proof.
  intros Size i a At; assert (Inside:(i<List.length (nodes tb))%nat).
  { apply nth_error_Some; rewrite At; discriminate. }
  split.
  - cbn [push nodes]; rewrite nth_error_app1 by exact Inside; exact At.
  - unfold derivedAt; cbn [push derived]; rewrite app_nth1 by lia; reflexivity.
Qed.
Theorem table_rows_extend_trans A I D fallback a b c :
  TableRowsExtend A I D fallback a b -> TableRowsExtend A I D fallback b c ->
  TableRowsExtend A I D fallback a c.
Proof.
  intros AB BC i x At; destruct (AB i x At) as [B DB].
  destruct (BC i x B) as [C DC]; split; [exact C|congruence].
Qed.
Print Assumptions table_rows_extend_push.
End AguaLArenaLevelTableExtension.
