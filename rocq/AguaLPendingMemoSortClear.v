(** A successful generation clear leaves the memo words untouched and
    advances the effective stamp unless its guard fails. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLFrontIdGet AguaLArenaMemoLayout AguaLPendingWorkerGraphEffects
  AguaLPendingMemoSortHits AguaLPendingMemoSortRows AguaLPendingMemoSortProgram
  AguaCheckerSourceProgram AguaCheckerSourcePart022.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLFrontIdGet AguaLArenaMemoLayout AguaLPendingWorkerGraphEffects
  AguaLPendingMemoSortRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMemoSortClear.
Local Notation P := AguaCheckerSourceProgram.
Local Notation S := AguaLPendingMemoSortHits.schema.
Module B := AguaLPendingMemoSortProgram.
Lemma code : lookup P "ilpl_clear" = Some AguaCheckerSourceFn0718.
Proof. reflexivity. Qed.
Lemma one : U (W 1) = 1. Proof. reflexivity. Qed.
Lemma double : add (W 1) (W 1) = W 2. Proof. reflexivity. Qed.
Lemma other : W 57 <> W 56.
Proof. intro Eq. apply (f_equal U) in Eq. discriminate. Qed.
Local Opaque AguaCheckerSourceProgram W U add ld64 run exec invoke X64Words.eqb.
Lemma advance x : add x (W 2) <> W 0 ->
  U (add x (W 1)) < U (add (add x (W 1)) (W 1)).
Proof.
  intro Nonzero. rewrite <-double,<-add_assoc in Nonzero.
  set (stamp := add x (W 1)) in *.
  pose proof (U_range stamp).
  destruct (Z.eq_dec (U stamp + 1) wordModulus) as [Wrap|Normal].
  - exfalso. apply Nonzero. apply U_injective.
    rewrite add_unsigned,one,Wrap,Z.mod_same,AguaLPendingMemoSortHits.zero;lia.
  - rewrite add_unsigned,one,Z.mod_small;lia.
Qed.
Lemma clear k values s replies t :
  invoke P (exec P k) "ilpl_clear" values s = Ok (replies,t) ->
  words (heap t) (tier0 53) = words (heap s) (tier0 53) /\
  U (memoStamp S (heap s)) < U (memoStamp S (heap t)).
Proof.
  intro Run. destruct (@invoke_body _ _ _ _ _ _ _ _ code Run) as (r & u & Body & _ & Final).
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|]. rewrite exec_unroll in Body.
  cbn [body AguaCheckerSourceFn0718 step setHeap evalC evalCmp evalE evalBin evalArgs bind heap] in Body.
  destruct (ld64 (heap s) (tier0 1) (W 56)) as [x|err] eqn:Read;cbn [bind] in Body;[|discriminate].
  destruct (X64Words.eqb (add x (W 2)) (W 0)) eqn:Test;cbn [step evalE evalArgs evalBin bind] in Body;[discriminate|].
  rewrite ?Read in Body. cbn [bind] in Body.
  destruct (bound (W 56) (words (heap s) (tier0 1))) eqn:Inside;cbn [bind heap setHeap] in Body;[|discriminate].
  destruct (bound (W 57) (words (set64 (heap s) (tier0 1) (W 56) (add x (W 1))) (tier0 1)));
    cbn [bind] in Body;[|discriminate].
  injection Body as Flag Last. subst u t. split;[reflexivity|].
  unfold memoStamp. cbn [heap setHeap AguaLPendingMemoSortHits.schema memoControl].
  rewrite (read_word_set64_index _ _ _ _ _ other),read_word_set64,X64Words.eqb_refl,Inside.
  change (U (add (readWord (heap s) (tier0 1) (W 56)) (W 1)) < U (add (add x (W 1)) (W 1))).
  rewrite (front_id_ld64 _ _ _ _ Read).
  exact (advance x (proj1 (X64Words.eqb_false _ _) Test)).
Qed.
Lemma reset k values s replies t :
  invoke P (exec P k) "ilpl_clear" values s = Ok (replies,t) ->
  (forall j, U (cell (heap s) j 0) <= U (memoStamp S (heap s))) -> Table (heap t).
Proof.
  intros Run Upper. destruct (clear _ _ _ _ _ Run) as [Same More].
  apply fresh. intros j. unfold cell,readWord. rewrite Same. exact (Z.le_lt_trans _ _ _ (Upper j) More).
Qed.
End AguaLPendingMemoSortClear.
Print Assumptions AguaLPendingMemoSortClear.reset.
