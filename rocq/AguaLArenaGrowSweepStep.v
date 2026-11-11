(** Every successful actual sweep iteration matches one independent slot
    transition, whether the old slot is stale/free or live. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowMarks AguaLArenaGrowUpModel
  AguaLArenaGrowTop AguaLArenaGrowPrepareCode AguaLArenaGrowPlaceCode
  AguaLArenaGrowSweepModel AguaLArenaGrowSweepCode.
Import X64Words AguaL AguaLArenaGrowMarks AguaLArenaGrowUpModel
  AguaLArenaGrowTop AguaLArenaGrowPrepareCode AguaLArenaGrowPlaceCode
  AguaLArenaGrowSweepModel AguaLArenaGrowSweepCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowSweepStep.
Definition sweepSlotAt sa kind s := sweepSlot kind (tierA sa (locals s 0)) (locals s 1) (locals s 2)
  (locals s 5) (locals s 14) (sub (locals s 3) (W 1)) (rangesOf s) (heap s).
Definition SweepFrame s t := forall j,j<>3%nat -> j<>7%nat -> j<>9%nat -> j<>10%nat -> j<>11%nat -> j<>12%nat ->
  j<>15%nat -> j<>16%nat -> j<>17%nat -> j<>18%nat -> j<>19%nat -> j<>20%nat -> j<>21%nat -> locals t j=locals s j.
Local Opaque U W add sub mul.
Theorem sweep_step_success p fuel sa kind s r t : 0<U (locals s 1) ->
  step p (exec p fuel) (sweepBody sa kind) s=Ok (r,t) ->
  r=Normal /\ (heap t,rangesOf t)=sweepSlotAt sa kind s /\
  locals t 3=sub (locals s 3) (W 1) /\ SweepFrame s t.
Proof.
  intros Positive Run; rewrite sweep_body_split in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (sweepLoad sa) s) as [[signal mid]|err] eqn:Load;
    cbn [bind] in Run; [|discriminate].
  destruct (sweep_load_success p (exec p fuel) sa s signal mid Load) as [Signal State]; subst signal mid.
  cbn [evalC evalE evalCmp bind] in Run.
  change ((if U (locals s 14)<?U (upRead (heap s) (tierA sa (locals s 0)) (locals s 5) (sub (locals s 3) (W 1)))
    then step p (exec p fuel) (topBlock sa kind) (sweepLoadState sa s)
    else Ok (Normal,sweepLoadState sa s))=Ok (r,t)) in Run.
  destruct (U (locals s 14)<?U (upRead (heap s) (tierA sa (locals s 0)) (locals s 5) (sub (locals s 3) (W 1)))) eqn:Live.
  - destruct (top_block_success p fuel sa kind (sweepLoadState sa s) r t Positive Run) as [Signal [Model Frame]].
    split; [exact Signal|]; split.
    + unfold sweepSlotAt,sweepSlot; rewrite Live; exact Model.
    + split.
      * rewrite (Frame 3%nat) by discriminate; reflexivity.
      * unfold SweepFrame; intros j H Seven Value Key Hash Home A B C A0 A1 B0 B1.
        rewrite Frame by assumption; cbn [sweepLoadState setLoc locals].
        rewrite (proj2 (Nat.eqb_neq j 9) Value),(proj2 (Nat.eqb_neq j 3) H); reflexivity.
  - inversion Run; subst r t; split; [reflexivity|]; split.
    + unfold sweepSlotAt,sweepSlot; rewrite Live; reflexivity.
    + split; [reflexivity|]; unfold SweepFrame; intros j H Seven Value Key Hash Home A B C A0 A1 B0 B1.
      cbn [sweepLoadState setLoc locals]; rewrite (proj2 (Nat.eqb_neq j 9) Value),(proj2 (Nat.eqb_neq j 3) H); reflexivity.
Qed.
Print Assumptions sweep_step_success.
End AguaLArenaGrowSweepStep.
