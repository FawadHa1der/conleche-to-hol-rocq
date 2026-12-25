(** Extend temporary recursor restoration to preserve Stack (array 135
    below CTL[128]). Every stable helper preserves CTL[128] and array 135,
    class_fe_r only pushes temporary records satisfying Fits, and
    env_pop_temp only decrements CTL[128] without writing array 135. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLProtectedArray
  AguaLProtectedControlCell AguaLPendingRuleHistories AguaLPendingRuleRecursor
  AguaLPendingRuleBanks AguaLPendingRuleHeaders AguaLPendingBlockCheck
  AguaLPendingBlockGen AguaLPendingBlockTemps AguaLPendingBasisWidth
  AguaLPendingTempListScratchIwParam AguaLPendingRuleIndexListStack
  AguaLPendingRuleRestore AguaLPendingRuleRestoreBuild
  AguaLPendingRuleRestoreBridgeBanks AguaLPendingRuleRestoreBridge
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaCheckerSourcePart006 AguaCheckerSourcePart007 AguaCheckerSourcePart008
  AguaCheckerSourcePart014 AguaCheckerSourcePart018 AguaCheckerSourcePart019.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaLArenaWriteRecord
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLProtectedArray AguaLProtectedControlCell
  AguaLPendingBlockTemps AguaLAbiLayout AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleRestoreStack.
Local Notation P := AguaCheckerSourceProgram.
Local Notation pool := AguaLEnvRecReadback.active.
Local Notation slot := (tier0 135).
Local Notation count := AguaLPendingRuleIndexListStack.count.
Local Notation block := AguaLPendingRuleBanks.block.
Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.

Definition stable_clean f :=
  negb (String.eqb f "promote_ci_list") &&
  negb (String.eqb f "check_b") &&
  AguaLPendingRuleRestoreBridgeBanks.stable f.

Lemma stable_clean_check :
  arrayProgramSafeb 135 stable_clean P = true /\
  controlProgramSafeb (W 128) stable_clean P = true.
Proof. vm_compute. split; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub mul X64Words.eqb ld64 bound set64
  exec invoke run abiFuelM.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma stable_clean_same k f args m vs t :
  stable_clean f = true ->
  run P k f args m = Ok (vs,t) ->
  count t = count m /\ words t slot = words m slot.
Proof.
  intros Safe Run. split.
  - exact (call_control_preserved (W 128) stable_clean P k f args
      (State m (localsInit [])) vs (State t (localsInit []))
      (control_program_closed _ _ _ (proj2 stable_clean_check)) Safe
      (from_run _ _ _ _ _ _ Run)).
  - exact (call_array_preserved 135 stable_clean P k f args
      (State m (localsInit [])) vs (State t (localsInit []))
      (array_program_closed _ _ _ (proj1 stable_clean_check)) Safe
      (from_run _ _ _ _ _ _ Run) slot eq_refl).
Qed.

Lemma pop_shape fuel v h stamp p m vs t :
  run P fuel "env_pop_temp" [v;h;stamp;p] m = Ok (vs,t) ->
  U (count t) <= U (count m) /\ words t slot = words m slot.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ env_pop_temp_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0454 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  destruct (run P k "env_row_set" [h;stamp;p] m) as [[row mid]|err] eqn:SetRow;
    reduce_body Body; [|discriminate].
  destruct (AguaLPendingRuleIndexListStack.same k "env_row_set" [h;stamp;p] m row mid
    eq_refl SetRow) as [CountMid SlotsMid].
  destruct (ld64 mid (tier0 1) (W 128)) as [counter|err] eqn:Load; reduce_body Body; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Load) as CounterEq.
  change (count mid = counter) in CounterEq.
  apply (f_equal heap) in Final.
  destruct (X64Words.eqb counter (W 0)) eqn:Zero; reduce_body Body.
  - destruct (X64Words.eqb v (W 0)); reduce_body Body;
      (injection Body as Signal Done; subst last; cbn [heap setLoc] in Final; rewrite Final;
      rewrite CountMid; split; [lia|exact SlotsMid]).
  - destruct (bound (W 128) (words mid (tier0 1))) eqn:Bound; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingBasisWidth.pred counter Zero) as Dec.
    pose proof (U_range (sub counter (W 1))).
    assert (NewCount : count (set64 mid (tier0 1) (W 128) (sub counter (W 1))) = sub counter (W 1)).
    { unfold count. exact (read_word_here _ _ _ _ Bound). }
    assert (SameSlots : words (set64 mid (tier0 1) (W 128) (sub counter (W 1))) slot = words m slot).
    { rewrite AguaLArenaWriteRecord.words_set64_other by discriminate. exact SlotsMid. }
    destruct (X64Words.eqb v (W 0)); reduce_body Body;
      (injection Body as Signal Done; subst last; cbn [heap setLoc setHeap] in Final;
      rewrite Final, NewCount; split; [rewrite <- CountMid, CounterEq; lia|exact SameSlots]).
Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation Fits := (AguaLPendingRuleHeaders.Fits input pins).
Local Notation Live := AguaLPendingRuleBanks.Live.
Local Notation Published := (AguaLPendingRuleRecursor.Published input pins).
Local Notation Stack := (AguaLPendingRuleIndexListStack.Stack input pins).
Local Notation Good := (AguaLPendingRuleRestore.Good input pins).
Local Notation later := (AguaLPendingRuleHeaders.later input pins).

Local Transparent ld64.
Lemma transport_stack m t :
  Keep (pool m) t ->
  U (count t) <= U (count m) ->
  words t slot = words m slot ->
  Stack m -> Stack t.
Proof.
  intros Kept Shrink Slots Old i q Range Read.
  unfold ld64 in Read. rewrite Slots in Read.
  exact (later m t q Kept (Old i q ltac:(lia) Read)).
Qed.
Local Opaque ld64.

Lemma stable_stack k f args m vs t :
  stable_clean f = true ->
  AguaLPendingBlockCheck.supported f (List.length args) = true ->
  PoolSmall m -> Stack m ->
  run P k f args m = Ok (vs,t) ->
  PoolSmall t /\ Stack t.
Proof.
  intros Safe Supp Small Old Call.
  pose proof (block k f args m vs t Supp Small Call) as Kept.
  destruct (stable_clean_same k f args m vs t Safe Call) as [CountEq SlotsEq].
  split; [exact (proj1 Kept)|].
  exact (transport_stack m t Kept ltac:(rewrite CountEq; lia) SlotsEq Old).
Qed.

Lemma pop_stack k v h stamp p m vs t :
  PoolSmall m -> Stack m ->
  run P k "env_pop_temp" [v;h;stamp;p] m = Ok (vs,t) ->
  PoolSmall t /\ Stack t.
Proof.
  intros Small Old Call.
  pose proof (block k "env_pop_temp" [v;h;stamp;p] m vs t eq_refl Small Call) as Kept.
  destruct (pop_shape k v h stamp p m vs t Call) as [Shrink SlotsEq].
  split; [exact (proj1 Kept)|].
  exact (transport_stack m t Kept Shrink SlotsEq Old).
Qed.

Lemma loop_stack k s sig t :
  PoolSmall (heap s) -> Stack (heap s) ->
  step P (exec P k) undo s = Ok (sig,t) ->
  sig = Normal /\ PoolSmall (heap t) /\ Stack (heap t).
Proof.
  revert s. induction k as [|k IH]; intros s Small Old Body.
  all: unfold undo in Body; reduce_body Body.
  all: destruct (U (W 0) <? U (locals s 3%nat)) eqn:Inside; reduce_body Body.
  2,4: injection Body as Signal Final; subst sig t; exact (conj eq_refl (conj Small Old)).
  all: destruct (ld64 (heap s) (tier0 200) (add (locals s 1) (sub (locals s 3) (W 1))))
    as [r|err]; reduce_body Body; [|discriminate].
  all: destruct (ld64 (heap s) (tier0 200) r) as [h|err]; reduce_body Body; [|discriminate].
  all: destruct (ld64 (heap s) (tier0 200) (add r (W 1)))
    as [stamp|err]; reduce_body Body; [|discriminate].
  all: destruct (ld64 (heap s) (tier0 200) (add r (W 2)))
    as [p|err]; reduce_body Body; [|discriminate].
  all: rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  all: match type of Body with
  | context [run ?pgm ?fuel "env_pop_temp" ?args ?mem0] =>
      destruct (run pgm fuel "env_pop_temp" args mem0) as [[vs next]|err] eqn:Pop;
        reduce_body Body; [|discriminate]
  end.
  - rewrite exec_zero in Body. discriminate.
  - rewrite exec_unroll in Body.
    destruct (pop_stack (Datatypes.S k) (locals s 0) h stamp p (heap s) vs next Small Old Pop)
      as [Small1 Stack1].
    match type of Body with
    | step _ _ _ ?after = _ => specialize (IH after)
    end.
    cbn [locals setLoc setLocs Nat.eqb hd tl heap] in IH.
    exact (IH Small1 Stack1 Body).
Qed.

Local Opaque undo.
Theorem restore_stack fuel v ptr n m values t :
  PoolSmall m -> Stack m ->
  run P fuel "gen_rec_check_pop_all" [v;ptr;n] m = Ok (values,t) ->
  PoolSmall t /\ Stack t.
Proof.
  intros Small Old Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ gen_rec_check_pop_all_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. rewrite pop_body in Body. unfold popBody in Body. reduce_body Body.
  match type of Body with
  | context [step ?pgm ?e undo ?start] =>
      destruct (step pgm e undo start) as [[r middle]|err] eqn:Walk;
        cbn [bind] in Body; [|discriminate]
  end.
  destruct (loop_stack k (setLoc (State m (localsInit [v;ptr;n])) 3 n) r middle Small Old Walk)
    as [SignalEnd Valid].
  subst r. reduce_body Body. injection Body as Signal Done. subst last.
  apply (f_equal heap) in Final. cbn [heap] in Final. now rewrite Final.
Qed.

Lemma push_fits_stack k v p m vs t :
  PoolSmall m -> Stack m -> Fits m p ->
  run P k "env_push" [v;p] m = Ok (vs,t) ->
  PoolSmall t /\ Stack t.
Proof.
  intros Small Old Fit Call.
  pose proof (block k "env_push" [v;p] m vs t eq_refl Small Call) as Kept.
  split; [exact (proj1 Kept)|].
  intros i q Range Read.
  destruct (proj2 (AguaLPendingRuleIndexListStack.push k v p m vs t Call) i q Range Read)
    as [New|[Earlier From]].
  - subst q. exact (later m t p Kept Fit).
  - exact (later m t q Kept (Old i q Earlier From)).
Qed.

Local Tactic Notation "read_one" ident(Body) ident(x) :=
  match type of Body with
  | context [ld64 ?m ?a ?i] =>
      destruct (ld64 m a i) as [x|err]; reduce_body Body; [|discriminate Body]
  end.
Local Tactic Notation "next_call" ident(Body) ident(out) ident(m') ident(Inv) :=
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body;
  match type of Body with
  | context [run ?pgm ?fuel ?f ?args ?mem0] =>
      destruct (run pgm fuel f args mem0) as [[out m']|err] eqn:Inv;
        reduce_body Body; [|discriminate Body]
  end.

Lemma build_go_stack fuel cvs n major recs nr v i m values t :
  PoolSmall m -> Stack m ->
  run P fuel "class_fe_r_go" [cvs;n;major;recs;nr;v;i] m = Ok (values,t) ->
  PoolSmall t /\ Stack t.
Proof.
  revert cvs n major recs nr v i m values t.
  induction fuel as [|k IH]; intros cvs n major recs nr v i m values t Small Old Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ class_fe_r_go_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & _ & Final); [rewrite exec_zero in Body; discriminate|].
  apply (f_equal heap) in Final.
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0256 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)); reduce_body Body.
  { injection Body as Signal Done. subst sig last. cbn [heap] in Final.
    rewrite Final. exact (conj Small Old). }
  destruct (X64Words.eqb major (W 0)); reduce_body Body.
  { injection Body as Signal Done. subst sig last. cbn [heap] in Final.
    rewrite Final. exact (conj Small Old). }
  read_one Body ptr. read_one Body h.
  next_call Body row a Read.
  destruct (U i <? U nr); reduce_body Body.
  1: read_one Body recptr; read_one Body second; read_one Body first.
  all: next_call Body info b Alloc.
  all: next_call Body pushed c Push.
  all: next_call Body logged u Log.
  all: next_call Body rest middle Tail.
  all: next_call Body undos after Cons.
  all: injection Body as Signal Done; subst sig last;
    cbn [heap setLoc setLocs] in Final; rewrite Final.
  all: destruct (stable_stack k "env_row_get" [h] m row a eq_refl eq_refl Small Old Read)
    as [SmallA StackA].
  all: destruct (stable_stack k "class_fe_r_rec" _ a info b eq_refl eq_refl SmallA StackA Alloc)
    as [SmallB StackB].
  all: pose proof (AguaLPendingRuleHeaders.temporary_fits input pins k _
    (State a (localsInit [])) info (State b (localsInit [])) SmallA
    (from_run _ _ _ _ _ _ Alloc)) as FitInfo.
  all: destruct (push_fits_stack k v (hd (W 0) info) b pushed c SmallB StackB FitInfo Push)
    as [SmallC StackC].
  all: destruct (stable_stack k "rec3" _ c logged u eq_refl eq_refl SmallC StackC Log)
    as [SmallU StackU].
  all: destruct (IH _ _ _ _ _ _ _ u rest middle SmallU StackU Tail)
    as [SmallM StackM].
  all: exact (stable_stack k "sl_cons" _ middle undos after eq_refl eq_refl SmallM StackM Cons).
Qed.

Theorem build_stack fuel shape cvs n classes major v m values t :
  PoolSmall m -> Stack m ->
  run P fuel "class_fe_r" [shape;cvs;n;classes;major;v] m = Ok (values,t) ->
  PoolSmall t /\ Stack t.
Proof.
  intros Small Old Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ class_fe_r_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0255 body] in Body. reduce_body Body.
  read_one Body recs. read_one Body nr.
  next_call Body out next Go.
  injection Body as Signal Done. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setLocs] in Final.
  rewrite Final. exact (build_go_stack _ _ _ _ _ _ _ _ _ _ _ Small Old Go).
Qed.

Theorem generate_stack fuel args m values t :
  PoolSmall m -> Stack m ->
  run P fuel "gen_rec_check" args m = Ok (values,t) ->
  PoolSmall t /\ Stack t.
Proof.
  intros Small Old Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBlockGen.gen_rec_check_code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0603 body] in Body. reduce_body Body.
  next_call Body prepared pre Prep.
  read_one Body majors. read_one Body num.
  next_call Body temp a Push.
  next_call Body clear b Flush.
  read_one Body ptr. read_one Body cnt.
  next_call Body rules c Check.
  next_call Body restored popped Pop.
  next_call Body flushed after Done.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setLocs] in Final. rewrite Final.
  destruct (stable_stack k "gen_rec_check_prep" _ m prepared pre eq_refl eq_refl Small Old Prep)
    as [S1 K1].
  destruct (build_stack k _ _ _ _ _ _ pre temp a S1 K1 Push) as [S2 K2].
  destruct (stable_stack k "flush_caches" [] a clear b eq_refl eq_refl S2 K2 Flush) as [S3 K3].
  destruct (stable_stack k "class_recs_rules_ok" _ b rules c eq_refl eq_refl S3 K3 Check) as [S4 K4].
  destruct (restore_stack k _ _ _ c restored popped S4 K4 Pop) as [S5 K5].
  exact (stable_stack k "flush_caches" [] popped flushed after eq_refl eq_refl S5 K5 Done).
Qed.

Theorem wrapper_stack fuel args m values t :
  PoolSmall m -> Stack m ->
  run P fuel "check_block_rec" args m = Ok (values,t) ->
  PoolSmall t /\ Stack t.
Proof.
  intros Small Old Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBlockGen.check_block_rec_code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0202 body] in Body. reduce_body Body.
  next_call Body out next Call.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setLocs] in Final.
  rewrite Final. exact (generate_stack k _ m out next Small Old Call).
Qed.

Theorem reached owner k outputs f es s args vs t :
  At owner (Datatypes.S k) (Call outputs f es) s ->
  (f = "gen_rec_check" \/ f = "check_block_rec") ->
  invoke P (exec P k) f args s = Ok (vs,t) ->
  Live (heap s) -> Published (heap s) -> Stack (heap s) ->
  Live (heap t) /\ Published (heap t) /\ Stack (heap t).
Proof.
  intros Path Choice Call Valid Known Stack0.
  destruct (AguaLPendingRuleRestoreBridge.reached input pins owner k outputs f es s args vs t
    Path Choice Call Valid Known) as [[Live1 Pub1] _].
  pose proof (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ Path) as Small.
  pose proof (as_run _ _ _ _ _ _ Call) as Exec.
  assert (Stack1 : Stack (heap t)).
  { destruct Choice as [-> | ->].
    - exact (proj2 (generate_stack k args (heap s) vs (heap t) Small Stack0 Exec)).
    - exact (proj2 (wrapper_stack k args (heap s) vs (heap t) Small Stack0 Exec)). }
  exact (conj Live1 (conj Pub1 Stack1)).
Qed.
End Loaded.
End AguaLPendingRuleRestoreStack.
Print Assumptions ConLeche.AguaLPendingRuleRestoreStack.AguaLPendingRuleRestoreStack.stable_clean_check
  ConLeche.AguaLPendingRuleRestoreStack.AguaLPendingRuleRestoreStack.stable_clean_same
  ConLeche.AguaLPendingRuleRestoreStack.AguaLPendingRuleRestoreStack.pop_shape
  ConLeche.AguaLPendingRuleRestoreStack.AguaLPendingRuleRestoreStack.restore_stack
  ConLeche.AguaLPendingRuleRestoreStack.AguaLPendingRuleRestoreStack.build_stack
  ConLeche.AguaLPendingRuleRestoreStack.AguaLPendingRuleRestoreStack.generate_stack
  ConLeche.AguaLPendingRuleRestoreStack.AguaLPendingRuleRestoreStack.wrapper_stack
  ConLeche.AguaLPendingRuleRestoreStack.AguaLPendingRuleRestoreStack.reached.
