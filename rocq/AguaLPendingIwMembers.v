(** The member vector and each row's width field are below the
    allocation frontier. Record the actual list of widths, so that
    a later read can be compared without making any assumption on
    the constructor count. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingBlockPairing AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLFrontIdGet.
Module AguaLPendingIwMembers.

Inductive Old (m : mem) : word -> word -> list word -> Prop :=
| Nil ptr n : X64Words.eqb n (W 0) = true -> Old m ptr n []
| More ptr n widths :
    X64Words.eqb n (W 0) = false ->
    U ptr < top m ->
    U (add (cell m ptr) (W 3)) < top m ->
    Old m (add ptr (W 1)) (sub n (W 1)) widths ->
    Old m ptr n (cell m (add (cell m ptr) (W 3)) :: widths).

Definition Present m p :=
  exists widths, Old m (cell m p) (cell m (add p (W 1))) widths.

Local Opaque AguaCheckerSourceProgram W U add sub mul X64Words.eqb ld64 set64 bound.

Lemma top_bound m : top m < wordModulus.
Proof. unfold top. exact (proj2 (U_range _)). Qed.

Lemma more_at m t ptr n widths row :
  Grows m t ->
  X64Words.eqb n (W 0) = false -> U ptr < top t ->
  cell t ptr = row -> U (add row (W 3)) < top m ->
  Old t (add ptr (W 1)) (sub n (W 1)) widths ->
  Old t ptr n (cell m (add row (W 3)) :: widths).
Proof.
  intros [Bound Same] Nonzero Here Read OldRow Tail.
  rewrite <- (Same _ OldRow), <- Read. apply More; [exact Nonzero|exact Here| |exact Tail].
  rewrite Read. lia.
Qed.

Lemma keep m t ptr n widths : Grows m t -> Old m ptr n widths -> Old t ptr n widths.
Proof.
  intros Grow Rows. induction Rows as [ptr n Zero|ptr n widths Count Here Row Tail IH].
  - apply Nil. exact Zero.
  - pose proof (proj1 Grow) as Bound.
    exact (more_at m t ptr n widths (cell m ptr) Grow Count ltac:(lia) (proj2 Grow ptr Here) Row IH).
Qed.

Lemma present_keep m t shape :
  U shape + 9 <= top m -> Grows m t -> Present m shape -> Present t shape.
Proof.
  intros Bound Grow [widths Rows]. exists widths.
  pose proof (top_bound m).
  assert (Here : U (add shape (W 1)) < top m) by (rewrite offset by lia; lia).
  rewrite (proj2 Grow shape ltac:(lia)), (proj2 Grow _ Here).
  exact (keep _ _ _ _ _ Grow Rows).
Qed.

Lemma widths_unique m ptr n widths others :
  Old m ptr n widths ->
  AguaLPendingBlockPairing.Widths m ptr n others -> widths = others.
Proof.
  intro Rows. revert others.
  induction Rows as [ptr n Zero|ptr n widths Count Here Row Tail IH]; intros others Other.
  - inversion Other; subst; [reflexivity|congruence].
  - inversion Other as [|x l r w rest NZ Cell Width Later]; subst; [congruence|].
    unfold cell. rewrite (front_id_ld64 _ _ _ _ Cell), (front_id_ld64 _ _ _ _ Width).
    f_equal. exact (IH _ Later).
Qed.

End AguaLPendingIwMembers.
Print Assumptions AguaLPendingIwMembers.more_at AguaLPendingIwMembers.keep
   AguaLPendingIwMembers.present_keep AguaLPendingIwMembers.widths_unique.
