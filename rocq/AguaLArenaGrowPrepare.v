(** Complete ktopP: checked key load, concrete hash/home and optional actual
    upward probe. No hash or loop refinement is assumed as a premise. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowHash
  AguaLArenaGrowUpCode AguaLArenaGrowUpModel AguaLArenaGrowUpStep AguaLArenaGrowUpLoop AguaLArenaGrowUpBlock
  AguaLArenaGrowPrepareCode AguaLArenaGrowPrepareHead.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowHash
  AguaLArenaGrowUpCode AguaLArenaGrowUpModel AguaLArenaGrowUpStep AguaLArenaGrowUpLoop AguaLArenaGrowUpBlock
  AguaLArenaGrowPrepareCode AguaLArenaGrowPrepareHead.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowPrepare.
Definition PrepareFrame s t := forall j,j<>7%nat -> j<>10%nat -> j<>11%nat -> j<>12%nat ->
  j<>15%nat -> j<>16%nat -> j<>17%nat -> locals t j=locals s j.
Definition Prepared sa kind s t := heap t=heap s /\ PrepareFrame s t /\
  locals t 10=topKeyWord sa s /\ locals t 11=growthHash kind (topKeyWord sa s) /\
  locals t 12=topTarget sa kind s /\ locals t 7=topTestValue sa kind s.
Local Opaque U W add mul.
Lemma top_prepare_split p k sa kind s : step p k (topPrepare sa kind) s=
  step p k (Seq (topReadyCode sa kind)
    (Ite (Compare Ult (Var 3) (Var 12)) (upBlock sa) (Assign 7 (Var 9)))) s.
Proof.
  cbn [topPrepare topReadyCode step]; destruct (step p k (topKey sa) s) as [[signal mid]|err];
    cbn [bind]; [destruct signal; cbn [bind]|]; try reflexivity.
  rewrite grow_hash_run; reflexivity.
Qed.
Theorem top_prepare_success p fuel sa kind s r t : 0<U (locals s 1) ->
  step p (exec p fuel) (topPrepare sa kind) s=Ok (r,t) -> r=Normal /\ Prepared sa kind s t.
Proof.
  intros Positive Run; rewrite top_prepare_split in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (topReadyCode sa kind) s) as [[signal mid]|err] eqn:Ready;
    cbn [bind] in Run; [|discriminate].
  destruct (top_ready_success p (exec p fuel) sa kind s signal mid Ready) as [Signal State]; subst signal mid.
  cbn [evalC evalE evalCmp bind] in Run.
  rewrite top_ready_home,(top_ready_other sa kind s 3) in Run by discriminate.
  destruct (U (locals s 3)<?U (topHomeWord sa kind s)) eqn:Above; cbn [bind] in Run.
  - assert (Bound:U (locals (topReadyState sa kind s) 12)<U (locals (topReadyState sa kind s) 1)).
    { rewrite top_ready_home,top_ready_other by discriminate; apply home_bounded; exact Positive. }
    destruct (up_block_success p fuel sa (topReadyState sa kind s) r t Bound Run)
      as [Signal [Heap [Frame [Probe [Loaded [Range Stop]]]]]].
    split; [exact Signal|]; unfold Prepared; split; [rewrite Heap; apply top_ready_heap|]; split.
    + unfold PrepareFrame; intros; rewrite Frame,top_ready_other by assumption; reflexivity.
    + split; [rewrite Frame by discriminate; apply top_ready_key|]; split.
      * rewrite Frame by discriminate; apply top_ready_hash.
      * split.
        -- rewrite Probe; unfold upProbeAt,topTarget; rewrite Above,top_ready_heap,top_ready_home,
             !top_ready_other by discriminate; reflexivity.
        -- rewrite Loaded; unfold upRead; rewrite Heap,Probe; unfold upProbeAt,topTestValue,topTarget.
           rewrite Above,top_ready_heap,top_ready_home,!Frame,!top_ready_other by discriminate; reflexivity.
  - cbn [step evalE bind] in Run; injection Run as Signal State; subst r t.
    split; [reflexivity|]; unfold Prepared; split; [apply top_ready_heap|]; split.
    + unfold PrepareFrame; intros j Seven Key Hash Home A B C; cbn [setLoc locals].
      rewrite (proj2 (Nat.eqb_neq j 7) Seven); apply top_ready_other; assumption.
    + split; [apply top_ready_key|]; split; [apply top_ready_hash|]; split.
      * unfold topTarget; rewrite Above; apply top_ready_home.
      * unfold topTestValue; rewrite Above.
        change (locals (topReadyState sa kind s) 9=locals s 9); apply top_ready_other; discriminate.
Qed.
Print Assumptions top_prepare_success.
End AguaLArenaGrowPrepare.
