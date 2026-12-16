(** The actual output routine tests RDI against 639 before reading
    the signed displacement at 1454308 + 4 * (RDI >> 2). The checker
    table covers that read even for internal, class-zero errors. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CompilerBin X64OutputReason
  AguaL AguaLStatementContract AguaLCheckerVerdictData AguaLAbortClass
  AguaLDriverPhases AguaLDriverErrorObservation AguaLDriverAbortClass
  AguaLPendingFailure AguaLPendingFailedReads.
Import X64Words X64 X64CompilerBin X64OutputReason AguaLStatementContract
  AguaLAbortClass AguaLDriverPhases AguaLDriverErrorObservation
  AguaLDriverAbortClass AguaLPendingFailure AguaLPendingFailedReads.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLReasonWord.

Local Lemma table_size : List.length reasonTags = 160%nat.
Proof. reflexivity. Qed.
Local Lemma first_tag : nth_error reasonTags O = Some 0.
Proof. reflexivity. Qed.
Local Lemma small_tags :
  forallb (fun n => (0 <=? n) && (n <=? 2)) reasonTags = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque reasonTags phases phaseA.
Local Lemma tag_range i t :
  nth_error reasonTags i = Some t -> 0 <= t <= 2.
Proof.
  intro At.
  pose proof small_tags as Small.
  apply forallb_forall with (x:=t) in Small; [|exact (nth_error_In _ _ At)].
  rewrite andb_true_iff, !Z.leb_le in Small. exact Small.
Qed.

Lemma source_shift code : Z.of_nat (reason code) = why code.
Proof.
  unfold reason. rewrite Z2Nat.id by exact (proj1 (U_range _)).
  unfold evalBin. rewrite (U_W 2).
  change (U (W (Z.shiftr (U code) 2)) = U code / 4).
  rewrite Z.shiftr_div_pow2 by lia.
  change (U (W (U code / 4)) = U code / 4).
  rewrite U_W. apply Z.mod_small.
  pose proof (U_range code). split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; [lia|]. unfold wordModulus in *. lia.
Qed.

Lemma source_mask code : U (checker_error_tag code) = tag code.
Proof.
  unfold checker_error_tag, evalBin. rewrite (U_W 3).
  change (U (W (Z.land (U code) (Z.ones 2))) = U code mod 4).
  rewrite Z.land_ones by lia. change (U (W (U code mod 4)) = U code mod 4).
  rewrite U_W. apply Z.mod_small.
  pose proof (Z.mod_pos_bound (U code) 4 ltac:(lia)). unfold wordModulus. lia.
Qed.

Local Opaque U W classBits checker_error_tag reason.
Definition ReasonIndex code :=
  0 <= U code <= 639 /\
  0 <= why code < 160 /\
  0 <= tag code <= 2 /\
  nth_error reasonTags (reason code) = Some (tag code) /\
  (tag code <> 0 -> 0 < why code).

Theorem bounded code : Listed code -> ReasonIndex code.
Proof.
  intros [_ (t & At & Class)].
  pose proof (tag_range _ _ At) as Range.
  assert (Index : (reason code < 160)%nat).
  { rewrite <- table_size. apply nth_error_Some. rewrite At. discriminate. }
  assert (Eq : tag code = t).
  { rewrite <- source_mask, <- same_class, Class, U_W.
    apply Z.mod_small. unfold wordModulus. lia. }
  subst t.
  assert (Why : 0 <= why code < 160).
  { rewrite <- source_shift. lia. }
  split.
  - clear - Why. unfold why in Why.
    pose proof (Z.div_mod (U code) 4 ltac:(lia)).
    pose proof (Z.mod_pos_bound (U code) 4 ltac:(lia)). lia.
  - split; [exact Why|]. split; [exact Range|]. split; [exact At|].
    intro Nonzero.
    assert (Pos : reason code <> O).
    { intro Zero. rewrite Zero, first_tag in At. injection At as Equal.
      exact (Nonzero (eq_sym Equal)). }
    rewrite <- source_shift. lia.
Qed.

Definition Trace input pins e :=
  e = AguaL.Aborted (errorCode e) /\
  (phaseA input pins = AguaL.Error e \/ FailureTrace input pins (errorCode e)).

Theorem failure input pins e :
  phases input pins = AguaL.Error e ->
  ReasonIndex (errorCode e) /\ (tag (errorCode e) <> 0 -> Trace input pins e).
Proof.
  intro Run. pose proof (AguaLDriverAbortClass.report input pins e _ Run eq_refl) as Safe.
  split; [exact (bounded _ (proj1 Safe))|].
  intro Nonzero.
  assert (NonzeroWord : checker_error_tag (errorCode e) <> W 0).
  { intro Zero. apply Nonzero. rewrite <- source_mask, Zero, U_W. reflexivity. }
  pose proof (nonzero_tag_abort e _ eq_refl NonzeroWord) as IsAborted.
  split; [exact IsAborted|].
  destruct (proj2 (proj2 (locate _ _ _ Safe NonzeroWord))) as [Early|Failed].
  - left. rewrite IsAborted. exact Early.
  - right. exact (failed_reads _ _ _ Failed).
Qed.

End AguaLReasonWord.
