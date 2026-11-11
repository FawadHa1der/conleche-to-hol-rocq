(** Complete live-entry sweep step, from checked source loads and hashes
    through the finite probe to actual memory placement and deferred ranges. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowMarks AguaLArenaGrowHash AguaLArenaGrowPlaceCode
  AguaLArenaGrowPlaceStep AguaLArenaGrowPlaceModel AguaLArenaGrowPrepareCode AguaLArenaGrowPrepare.
Import X64Words AguaL AguaLArenaGrowMarks AguaLArenaGrowHash AguaLArenaGrowPlaceCode
  AguaLArenaGrowPlaceStep AguaLArenaGrowPlaceModel AguaLArenaGrowPrepareCode AguaLArenaGrowPrepare.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowTop.
Definition topBlock sa kind := Seq (topPrepare sa kind) (topPlace sa).
Definition topModel sa kind s :=
  placement (tierA sa (locals s 0)) (locals s 2) (locals s 5) (locals s 14) (locals s 3)
    (topTarget sa kind s) (topTestValue sa kind s) (locals s 9) (topKeyWord sa s) (rangesOf s) (heap s).
Definition TopFrame s t := forall j,j<>7%nat -> j<>10%nat -> j<>11%nat -> j<>12%nat ->
  j<>15%nat -> j<>16%nat -> j<>17%nat -> j<>18%nat -> j<>19%nat -> j<>20%nat -> j<>21%nat ->
  locals t j=locals s j.
Local Opaque U W add mul.
Theorem prepared_placement sa kind s t : Prepared sa kind s t ->
  (heap (topPlaceState sa t),rangesOf (topPlaceState sa t))=topModel sa kind s.
Proof.
  intros [Heap [Frame [Key [Hash [Target Test]]]]]; rewrite top_place_model; unfold topModel,rangesOf;
    rewrite Heap,Key,Target,Test; unfold PrepareFrame in Frame; rewrite !Frame by discriminate; reflexivity.
Qed.
Theorem top_block_success p fuel sa kind s r t : 0<U (locals s 1) ->
  step p (exec p fuel) (topBlock sa kind) s=Ok (r,t) ->
  r=Normal /\ (heap t,rangesOf t)=topModel sa kind s /\ TopFrame s t.
Proof.
  intros Positive Run; cbn [topBlock step] in Run.
  destruct (step p (exec p fuel) (topPrepare sa kind) s) as [[signal mid]|err] eqn:Prepare;
    cbn [bind] in Run; [|discriminate].
  destruct (top_prepare_success p fuel sa kind s signal mid Positive Prepare) as [Signal Post]; subst signal.
  destruct (top_place_success p (exec p fuel) sa mid r t Run) as [Signal State]; subst t.
  split; [exact Signal|]; split; [apply prepared_placement; exact Post|].
  destruct Post as [_ [Frame _]]; unfold TopFrame,PrepareFrame in *; intros.
  rewrite top_place_other,Frame by assumption; reflexivity.
Qed.
Print Assumptions top_block_success.
End AguaLArenaGrowTop.
