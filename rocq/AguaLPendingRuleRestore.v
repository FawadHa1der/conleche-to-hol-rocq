(** The reverse pop loop transports both table invariants and the unconsumed
    undo records. A zero stamp requires no pointer provenance. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLArenaPoolReadback
  AguaLFrontIdGet AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteKeep
  AguaLPendingRuleHistories AguaLPendingRuleRecursor AguaLPendingNameFields
  AguaLPendingNameFrame AguaLPendingRuleCopies AguaLPendingBlockPush AguaLPendingBlockKeep
  AguaLPendingBlockCheck AguaLPendingEnvPush AguaLPendingTempListScratchIwParam
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingRuleBanks AguaLPendingRuleHeaders AguaLPendingRulePointers
  AguaLPendingRuleErase AguaLPendingBasisWidth AguaLPendingBlockRecord
  AguaLPendingIwPrefix AguaLPendingIwWrites AguaLPendingBlockTemps AguaLProtectedArray
  AguaCheckerSourcePart007 AguaCheckerSourcePart008 AguaCheckerSourcePart014
  AguaCheckerSourcePart019 AguaCheckerSourcePart043.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLArenaPoolReadback
  AguaLFrontIdGet AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLPendingRuleHistoryWindow
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingIwPrefix AguaLPendingBlockTemps AguaLProtectedArray.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleRestore.
Local Notation P := AguaCheckerSourceProgram.
Local Notation pool := AguaLEnvRecReadback.active.
Local Notation Row := AguaLPendingNameFields.Row.
Local Notation iw := AguaLPendingBlockRecord.cell.
Local Notation top := AguaLPendingBlockRecord.top.
Local Notation block := AguaLPendingRuleBanks.block.
Local Opaque AguaCheckerSourceProgram W U add sub mul X64Words.eqb ld64 bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

(** A zero stamp never revives a pointer. A nonzero stamp can only
    introduce the pointer passed to the temporary pop. The counter
    write cannot affect either half of any pair. *)
Lemma pop_rows fuel v h stamp p m vs t :
  run P fuel "env_pop_temp" [v;h;stamp;p] m = Ok (vs,t) ->
  forall q, Row t q -> Row m q \/ (stamp <> W 0 /\ q = p).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ env_pop_temp_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0454 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  destruct (run P k "env_row_set" [h;stamp;p] m) as [[row mid]|err] eqn:SetRow;
    reduce_body Body;[|discriminate].
  assert (Changed : forall q, Row mid q -> Row m q \/ (stamp <> W 0 /\ q = p)).
  { intros q Here. destruct (X64Words.eqb stamp (W 0)) eqn:Test.
    - apply X64Words.eqb_spec in Test. subst stamp. left.
      exact (AguaLPendingRuleErase.clear k h p m row mid SetRow q Here).
    - apply X64Words.eqb_false in Test.
      destruct (proj2 (AguaLPendingRuleBanks.install k h stamp p m row mid Test SetRow) q Here)
        as [New|Old];[right;split|left];assumption. }
  destruct (ld64 mid (tier0 1) (W 128)) as [counter|err];reduce_body Body;[|discriminate].
  apply (f_equal heap) in Final.
  destruct (X64Words.eqb counter (W 0));reduce_body Body.
  - destruct (X64Words.eqb v (W 0));reduce_body Body;
      injection Body as Signal Done;subst last;cbn [heap setLoc] in Final;rewrite Final;exact Changed.
  - destruct (bound (W 128) (words mid (tier0 1)));reduce_body Body;[|discriminate].
    assert (Other : ~ In 1%nat AguaLPendingNameFrame.banks)
      by (cbn [AguaLPendingNameFrame.banks In];intuition discriminate).
    destruct (X64Words.eqb v (W 0));reduce_body Body;
      injection Body as Signal Done;subst last;cbn [heap setLoc setHeap] in Final;
      rewrite Final;intros q Here;apply Changed;
      exact (proj1 (AguaLPendingRuleBanks.extra mid 1 (W 128) (sub counter (W 1)) q Other) Here).
Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation Fits := (AguaLPendingRuleHeaders.Fits input pins).
Local Notation Live := AguaLPendingRuleBanks.Live.
Local Notation Published := (AguaLPendingRuleRecursor.Published input pins).
Local Notation rows := (AguaLPendingRuleHeaders.rows input pins).
Local Notation later := (AguaLPendingRuleHeaders.later input pins).

Definition Good m := PoolSmall m /\ Live m /\ Published m.
Definition Saved m stamp p := stamp <> W 0 -> Fits m p.
Definition Entry m r := U r + 3 <= top m /\
  Saved m (iw m (add r (W 1))) (iw m (add r (W 2))).
Definition Undo m ptr n := AguaLPendingRulePointers.Vector (Entry m) m ptr n.

Lemma get k h m values t :
  Good m -> run P k "env_row_get" [h] m = Ok (values,t) ->
  Saved m (hd (W 0) values) (hd (W 0) (tl values)).
Proof.
  intros [_ Ready] Call Present.
  exact (proj1 (rows m) Ready _ (AguaLPendingNameFields.row _ _ _ _ _ Call Present)).
Qed.

Lemma saved_later m t stamp p :
  Keep (pool m) t -> Saved m stamp p -> Saved t stamp p.
Proof. intros Prior Was Present. exact (later m t p Prior (Was Present)). Qed.

Lemma entry_later m t r :
  Keep (pool m) t -> Grows m t -> Entry m r -> Entry t r.
Proof.
  intros Prior [Growth Same] [Inside Was].
  assert (Limit : top m < wordModulus)
    by (exact (proj2 (U_range (readWord m (tier0 1) (W 200))))).
  split;[lia|].
  rewrite (Same (add r (W 1))), (Same (add r (W 2))) by
    (rewrite AguaLPendingBlockRecord.offset by lia;lia).
  exact (saved_later _ _ _ _ Prior Was).
Qed.

Lemma undo_later m t ptr n :
  Keep (pool m) t -> Grows m t -> Undo m ptr n -> Undo t ptr n.
Proof.
  intros Prior Growth Data j Index.
  destruct (Data j Index) as [Bound Item].
  split;[exact (Z.lt_le_trans _ _ _ Bound (proj1 Growth))|].
  rewrite (proj2 Growth (add ptr (W j)) Bound). exact (entry_later _ _ _ Prior Growth Item).
Qed.

Theorem pop_good k v h stamp p m vs t :
  Good m -> Saved m stamp p ->
  run P k "env_pop_temp" [v;h;stamp;p] m = Ok (vs,t) ->
  Good t.
Proof.
  intros [Small Ready] Was Call.
  pose proof (block k "env_pop_temp" [v;h;stamp;p] m vs t eq_refl Small Call) as Kept.
  split;[exact (proj1 Kept)|]. apply (proj2 (rows t)). intros q Here.
  apply (later m t q Kept).
  destruct (pop_rows _ _ _ _ _ _ _ _ Call q Here) as [Old|[Present Same]].
  - exact (proj1 (rows m) Ready q Old).
  - subst q. exact (Was Present).
Qed.

Lemma pop_step k v ptr n m r h stamp p vs t :
  Good m -> Undo m ptr n -> U (W 0) < U n ->
  ld64 m (tier0 200) (add ptr (sub n (W 1))) = Ok r ->
  ld64 m (tier0 200) (add r (W 1)) = Ok stamp ->
  ld64 m (tier0 200) (add r (W 2)) = Ok p ->
  run P k "env_pop_temp" [v;h;stamp;p] m = Ok (vs,t) ->
  Good t /\ Undo t ptr (sub n (W 1)).
Proof.
  intros Ready Data Positive Slot Stamp Ptr Call.
  assert (Nonzero : X64Words.eqb n (W 0) = false).
  { apply X64Words.eqb_false. intro E. rewrite E in Positive. lia. }
  pose proof (AguaLPendingBasisWidth.pred n Nonzero) as Dec.
  pose proof (U_range (sub n (W 1))).
  destruct (Data (U (sub n (W 1))) ltac:(lia)) as [_ [_ Was]].
  rewrite W_U in Was. unfold iw in Was.
  rewrite (front_id_ld64 _ _ _ _ Slot), (front_id_ld64 _ _ _ _ Stamp),
    (front_id_ld64 _ _ _ _ Ptr) in Was.
  split;[exact (pop_good _ _ _ _ _ _ _ _ Ready Was Call)|].
  apply (undo_later m t ptr (sub n (W 1))
    (block k "env_pop_temp" [v;h;stamp;p] m vs t eq_refl (proj1 Ready) Call)
    (quiet_run "env_pop_temp" k [v;h;stamp;p] m vs t eq_refl Call)).
  intros j Index. apply Data. lia.
Qed.

Lemma loop_good k s sig t :
  Good (heap s) -> Undo (heap s) (locals s 1) (locals s 3) ->
  step P (exec P k) undo s = Ok (sig,t) ->
  sig = Normal /\ Good (heap t).
Proof.
  revert s. induction k as [|k IH]; intros s Ready Data Body.
  all: unfold undo in Body;reduce_body Body.
  all: destruct (U (W 0) <? U (locals s 3%nat)) eqn:Inside;reduce_body Body.
  2,4: injection Body as Signal Final;subst sig t;split;[reflexivity|exact Ready].
  all: destruct (ld64 (heap s) (tier0 200) (add (locals s 1) (sub (locals s 3) (W 1))))
    as [r|err] eqn:Slot;reduce_body Body;[|discriminate].
  all: destruct (ld64 (heap s) (tier0 200) r) as [h|err];reduce_body Body;[|discriminate].
  all: destruct (ld64 (heap s) (tier0 200) (add r (W 1)))
    as [stamp|err] eqn:Stamp;reduce_body Body;[|discriminate].
  all: destruct (ld64 (heap s) (tier0 200) (add r (W 2)))
    as [p|err] eqn:Ptr;reduce_body Body;[|discriminate].
  all: rewrite invoke_from_run in Body;cbn [heap setLoc setHeap] in Body.
  all: match type of Body with
  | context [run ?pgm ?fuel "env_pop_temp" ?args ?mem0] =>
      destruct (run pgm fuel "env_pop_temp" args mem0) as [[vs next]|err] eqn:Pop;
        reduce_body Body;[|discriminate]
  end.
  - rewrite exec_zero in Body. discriminate.
  - rewrite exec_unroll in Body. apply Z.ltb_lt in Inside.
    destruct (pop_step (Datatypes.S k) (locals s 0) (locals s 1) (locals s 3)
      (heap s) r h stamp p vs next Ready Data Inside Slot Stamp Ptr Pop)
      as [Valid Tail].
    match type of Body with
    | step _ _ _ ?after = _ => specialize (IH after)
    end.
    cbn [locals setLoc setLocs Nat.eqb hd tl heap] in IH.
    exact (IH Valid Tail Body).
Qed.

Local Opaque undo.
Theorem restore_good fuel v ptr n m values t :
  Good m -> Undo m ptr n ->
  run P fuel "gen_rec_check_pop_all" [v;ptr;n] m = Ok (values,t) ->
  Good t.
Proof.
  intros Ready Data Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ gen_rec_check_pop_all_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. rewrite pop_body in Body. unfold popBody in Body. reduce_body Body.
  match type of Body with
  | context [step ?pgm ?e undo ?start] =>
      destruct (step pgm e undo start) as [[r middle]|err] eqn:Walk;
        cbn [bind] in Body;[|discriminate]
  end.
  destruct (loop_good k (setLoc (State m (localsInit [v;ptr;n])) 3 n) r middle
    Ready Data Walk) as [SignalEnd Valid].
  subst r. reduce_body Body. injection Body as Signal Done. subst last.
  apply (f_equal heap) in Final. cbn [heap] in Final. now rewrite Final.
Qed.
End Loaded.
End AguaLPendingRuleRestore.
Print Assumptions ConLeche.AguaLPendingRuleRestore.AguaLPendingRuleRestore.pop_rows
  ConLeche.AguaLPendingRuleRestore.AguaLPendingRuleRestore.get
  ConLeche.AguaLPendingRuleRestore.AguaLPendingRuleRestore.saved_later
  ConLeche.AguaLPendingRuleRestore.AguaLPendingRuleRestore.entry_later
  ConLeche.AguaLPendingRuleRestore.AguaLPendingRuleRestore.undo_later
  ConLeche.AguaLPendingRuleRestore.AguaLPendingRuleRestore.pop_good
  ConLeche.AguaLPendingRuleRestore.AguaLPendingRuleRestore.pop_step
  ConLeche.AguaLPendingRuleRestore.AguaLPendingRuleRestore.loop_good
  ConLeche.AguaLPendingRuleRestore.AguaLPendingRuleRestore.restore_good.
