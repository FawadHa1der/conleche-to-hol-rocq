(** IW group vectors carry the width of each record, in order.  A copy
    reads only the old prefix while its destination is in the fresh range.
    The comparison at consumption uses successful loads, so no bound on
    the size of the physical IW array is required as a separate premise. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaWriteRecordValue AguaLArenaPromotionList AguaLEnvPromoteCv
  AguaLFrontIdGet AguaLPendingBlockRecord AguaLPendingBlockPairing
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwWrites AguaCheckerSourcePart043 AguaCheckerSourcePart047.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaWriteRecordValue AguaLArenaPromotionList AguaLEnvPromoteCv
  AguaLFrontIdGet AguaLPendingBlockRecord AguaLPendingBlockPairing AguaLPendingIwPrefix.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingIwList.

Definition Field limit m row w :=
  U row < limit /\ U (add row (W 1)) < limit /\ cell m (add row (W 1)) = w.
Definition OldRow m row w := Field (top m) m row w.

Fixpoint Rows (limit : Z) (m : mem) (ptr : word) (widths : list word) {struct widths} : Prop :=
  match widths with
  | [] => True
  | w :: rest => U ptr < limit /\ Field limit m (cell m ptr) w /\
                 Rows limit m (add ptr (W 1)) rest
  end.

Definition Vector m ptr n widths :=
  U n = Z.of_nat (List.length widths) /\ Rows (top m) m ptr widths.

Lemma rec2_code : lookup AguaCheckerSourceProgram "rec2" = Some AguaCheckerSourceFn1388.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma move_field limit later m t row w :
  limit <= later ->
  (forall q, U q < limit -> cell t q = cell m q) ->
  Field limit m row w -> Field later t row w.
Proof.
  intros Bound Same [Base [Inside Read]].
  split; [lia|]. split; [lia|]. rewrite Same by exact Inside. exact Read.
Qed.

Lemma move_rows limit later m t ptr widths :
  limit <= later ->
  (forall q, U q < limit -> cell t q = cell m q) ->
  Rows limit m ptr widths -> Rows later t ptr widths.
Proof.
  intros Bound Same. revert ptr.
  induction widths as [|w ws IH]; intros ptr Data; [exact I|].
  cbn [Rows] in Data |- *. destruct Data as (Inside & Read & More).
  split; [lia|]. split.
  - rewrite (Same ptr Inside). exact (move_field _ _ _ _ _ _ Bound Same Read).
  - exact (IH _ More).
Qed.

Lemma keep_row m t row w : Grows m t -> OldRow m row w -> OldRow t row w.
Proof. intros [Bound Same]. exact (move_field _ _ _ _ _ _ Bound Same). Qed.

Lemma keep m t ptr n widths :
  Grows m t -> Vector m ptr n widths -> Vector t ptr n widths.
Proof.
  intros [Bound Same] [Size Data].
  exact (conj Size (move_rows _ _ _ _ _ _ Bound Same Data)).
Qed.

Lemma zero : U (W 0) = 0.
Proof. rewrite U_W. reflexivity. Qed.

Lemma empty m ptr : Vector m ptr (W 0) [].
Proof. split; [exact zero|exact I]. Qed.

Theorem rec2 k cells w m values t :
  run AguaCheckerSourceProgram k "rec2" [cells;w] m = Ok (values,t) ->
  Grows m t /\ OldRow t (hd (W 0) values) w.
Proof.
  intro Run.
  destruct (AguaLPendingIwWrites.record_frame _ 2 k [cells;w] m values t
    AguaLPendingIwWrites.record2 ltac:(lia) ltac:(unfold wordModulus; lia) Run)
    as (Grow & Base & End & Safe).
  change (top t = top m + 2) in End.
  split; [exact Grow|]. unfold OldRow, Field. split; [lia|].
  split; [rewrite offset by lia; lia|].
  destruct (@invoke_body _ _ _ _ _ _ _ _ rec2_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct k as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1388 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "iw_alloc" [W 2] m)
    as [[ptr next]|err]; reduce_body Body; [|discriminate].
  do 2 match type of Body with
  | context [if bound ?addr ?xs then _ else _] =>
      destruct (bound addr xs) eqn:?; reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setHeap setLoc] in Final. subst t.
  rewrite Result. cbn [retVal hd]. unfold cell. apply read_word_here. assumption.
Qed.

(** At each recursive call, destination and source both advance one word.
    [limit] stays fixed at the frontier before the enclosing allocation. *)
Lemma copy_rows k limit dst src n m values t widths :
  run AguaCheckerSourceProgram k "iw_copy" [dst;src;n] m = Ok (values,t) ->
  U n = Z.of_nat (List.length widths) -> Rows limit m src widths ->
  limit <= U dst -> U dst + U n <= top m -> top m < wordModulus ->
  top t = top m /\ Rows (top t) t dst widths.
Proof.
  revert dst src n m values t widths.
  induction k as [|k IH]; intros dst src n m values t widths Run Size Data Start End Safe;
    destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingIwWrites.iw_loop
      (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final);
    [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaLPendingIwWrites.copyLoop body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  - injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    apply X64Words.eqb_spec in Empty. subst n. rewrite zero in Size.
    destruct widths; [exact (conj eq_refl I)|cbn [List.length] in Size; lia].
  - pose proof (AguaLPendingBasisWidth.pred _ Empty) as Dec.
    pose proof (U_range (sub n (W 1))) as Range.
    destruct widths as [|w rest]; cbn [List.length] in Size; [lia|].
    cbn [Rows] in Data. destruct Data as (Inside & Head & More).
    destruct (ld64 m (tier0 200) src) as [v|err] eqn:Load; reduce_body Body; [|discriminate].
    destruct (bound dst (words m (tier0 200))) eqn:Write; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setHeap] in Body.
    destruct (run AguaCheckerSourceProgram k "iw_copy"
      [add dst (W 1);add src (W 1);sub n (W 1)] (set64 m (tier0 200) dst v))
      as [[rs next]|err] eqn:Tail; reduce_body Body; [|discriminate].
    injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap setHeap setLoc] in Final. subst t.
    assert (Inc : U (add dst (W 1)) = U dst + 1) by (apply offset; lia).
    pose proof (store limit m dst v ltac:(lia) Start) as Written.
    pose proof (move_rows limit limit _ _ _ _ (Z.le_refl _) (proj2 Written) More) as Still.
    destruct (IH _ _ _ _ _ _ rest Tail ltac:(lia) Still ltac:(lia)
      ltac:(rewrite write_top; lia) ltac:(rewrite write_top; exact Safe)) as [Top RowsTail].
    rewrite write_top in Top. split; [exact Top|].
    cbn [Rows]. split; [lia|]. split; [|exact RowsTail].
    pose proof (AguaLPendingBlockRecord.copy _ _ _ _ _ _ _ Tail ltac:(lia)) as Earlier.
    rewrite (Earlier dst ltac:(lia)).
    assert (Stored : cell (set64 m (tier0 200) dst v) dst = v)
      by (apply read_word_here; exact Write).
    rewrite Stored. pose proof (front_id_ld64 _ _ _ _ Load) as Read.
    change (cell m src = v) in Read. rewrite <- Read.
    apply (move_field limit (top next) m next (cell m src) w).
    + lia.
    + intros q Old. rewrite (Earlier q ltac:(lia)). exact (proj2 Written q Old).
    + exact Head.
Qed.

Theorem cons k row ptr n m values t w widths :
  run AguaCheckerSourceProgram k "sl_cons" [row;ptr;n] m = Ok (values,t) ->
  OldRow m row w -> Vector m ptr n widths ->
  Vector t (hd (W 0) values) (hd (W 0) (tl values)) (w :: widths).
Proof.
  intros Run Old [Size Data].
  pose proof (keep_row _ _ _ _ (AguaLPendingIwWrites.cons _ _ _ _ _ _ _ Run) Old) as FieldAfter.
  destruct (@invoke_body _ _ _ _ _ _ _ _ sl_cons_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct k as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1509 body] in Body. reduce_body Body.
  destruct (X64Words.eqb (add n (W 1)) (W 0)) eqn:Guard; reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "iw_alloc" [add n (W 1)] m)
    as [[base next]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  destruct (bound (hd (W 0) base) (words next (tier0 200))) eqn:Write;
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "iw_copy" ?args ?start] =>
      destruct (run p fuel "iw_copy" args start) as [[rs after]|err] eqn:Copy;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
  rewrite Result. cbn [retVal hd tl].
  pose proof (AguaLPendingEnvPush.no_wrap _ Guard) as Count.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & Bump).
  pose proof (U_range n).
  assert (Inc : U (add (hd (W 0) base) (W 1)) = top m + 1).
  { rewrite offset by lia. lia. }
  pose proof (join _ _ _ _ Grow
    (store (top m) next (hd (W 0) base) row (proj1 Grow) ltac:(lia))) as Written.
  pose proof (move_rows _ _ _ _ _ _ (Z.le_refl _) (proj2 Written) Data) as Still.
  destruct (copy_rows _ _ _ _ _ _ _ _ _ Copy Size Still ltac:(lia)
    ltac:(rewrite write_top; lia) ltac:(rewrite write_top; lia)) as [Top More].
  rewrite write_top in Top.
  split; [cbn [List.length]; lia|].
  cbn [Rows]. split; [lia|]. split; [|exact More].
  rewrite (AguaLPendingBlockRecord.copy _ _ _ _ _ _ _ Copy ltac:(lia) (hd (W 0) base) ltac:(lia)).
  assert (Stored : cell (set64 next (tier0 200) (hd (W 0) base) row) (hd (W 0) base) = row)
    by (apply read_word_here; exact Write).
  rewrite Stored. exact FieldAfter.
Qed.

Theorem matches widths k params ptr n v m :
  Vector m ptr n widths -> Matches widths k params ptr n v m.
Proof.
  revert k ptr n v m.
  induction widths as [|w rest IH]; intros k ptr n v m [Size Data].
  - cbn [Matches]. apply X64Words.eqb_spec, U_injective.
    rewrite Size, zero. reflexivity.
  - cbn [List.length] in Size. cbn [Rows] in Data.
    destruct Data as (_ & Point & More). destruct Point as [_ [_ Width]].
    assert (Positive : X64Words.eqb n (W 0) = false).
    { apply X64Words.eqb_false. intro E. subst n. rewrite zero in Size. lia. }
    cbn [Matches]. split; [exact Positive|].
    intros row cells width pushed next Read _ Load Push.
    pose proof (front_id_ld64 _ _ _ _ Read) as Row.
    pose proof (front_id_ld64 _ _ _ _ Load) as Value.
    change (cell m ptr = row) in Row.
    change (cell m (add row (W 1)) = width) in Value.
    rewrite Row in Width. split; [rewrite <- Width; exact Value|].
    apply IH. eapply keep; [exact (quiet_run "cons_sum_ctors" _ _ _ _ _ eq_refl Push)|].
    split; [rewrite (AguaLPendingBasisWidth.pred _ Positive); lia|exact More].
Qed.

End AguaLPendingIwList.
Print Assumptions
  AguaLPendingIwList.keep_row
  AguaLPendingIwList.keep
  AguaLPendingIwList.empty
  AguaLPendingIwList.rec2
  AguaLPendingIwList.copy_rows
  AguaLPendingIwList.cons
  AguaLPendingIwList.matches.
