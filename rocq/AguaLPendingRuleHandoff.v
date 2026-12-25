(** Close the Phase-A environment-bank and stack provenance invariant
    through the entire check_a execution to Handoff. All eight prefix
    calls before install_fold_go preserve empty banks and zero CTL[128].
    Inside install_fold_go, every outer caller performs only IW stores
    and dispatches to proved mutators (env_push, promote_new_consts,
    gen_rec_check, check_block_rec) or bank/stack-stable EREC-extending
    helpers. After install_fold_go, par_compact preserves all three
    invariants into the final Handoff heap. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRec AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLEnvPromoteFlow
  AguaLEnvPromoteNew AguaLEnvPromoteVg AguaLProtectedArray AguaLProtectedControlCell
  AguaLInlineBody AguaLAbiLayout AguaLAbiInitialHeap AguaLDriverPhases AguaLPresizeLoaded
  AguaCheckerTable AguaCheckerModeCode AguaLPendingDriver AguaLPendingDeclSafe
  AguaLPendingBlockCheck AguaLPendingBlockKeep AguaLPendingIndBlock AguaLPendingRuleDeclKeep
  AguaLPendingRuleHistories AguaLPendingRuleRecursor AguaLPendingRuleBanks
  AguaLPendingRuleHeaders AguaLPendingRuleIndexListStack AguaLPendingRulePromoteConsts
  AguaLPendingRuleRestoreBridgeBanks AguaLPendingRuleRestoreStack
  AguaLPendingNameFields AguaLPendingNameFrame AguaLPendingRuleRomCi
  AguaLPendingTempListScratchIwParam AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLIwReset AguaLPendingDecode AguaLPendingValueCalls
  AguaLPendingVisits AguaLPendingWorkerOrder AguaLPendingGraphState
  AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingNameHeaders
  AguaLPendingLocalCalls AguaLPendingParamNamesSources
  AguaCheckerSourcePart000 AguaCheckerSourcePart005 AguaCheckerSourcePart015
  AguaCheckerSourcePart025 AguaCheckerSourcePart044.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaLArenaWriteRecord
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRec AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLProtectedArray AguaLProtectedControlCell
  AguaLAbiLayout AguaLAbiInitialHeap AguaLDriverPhases AguaLPendingDriver
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleHandoff.
Local Notation P := AguaCheckerSourceProgram.
Local Notation pool := AguaLEnvRecReadback.active.
Local Notation Row := AguaLPendingNameFields.Row.
Local Notation slot := (tier0 135).
Local Notation count := AguaLPendingRuleIndexListStack.count.
Local Notation stable_clean := AguaLPendingRuleRestoreStack.stable_clean.
Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.
Local Notation initial := AguaLPendingRuleRecursor.initial.

Lemma check_a_code : lookup P "check_a" = Some AguaCheckerSourceFn0174.
Proof. reflexivity. Qed.
Lemma fold_code : lookup P "install_fold_go" = Some AguaCheckerSourceFn0800.
Proof. reflexivity. Qed.
Lemma erec_vg_code : lookup P "erec_vg" = Some AguaCheckerSourceFn0481.
Proof. reflexivity. Qed.
Lemma rom_and_pin_code : lookup P "rom_and_pin" = Some AguaCheckerSourceFn1438.
Proof. reflexivity. Qed.
Lemma and_pin_ok_code : lookup P "and_pin_ok" = Some AguaCheckerSourceFn0020.
Proof. reflexivity. Qed.

Lemma erec_vg_fits : AguaLPendingBlockCheck.fits None (body AguaCheckerSourceFn0481) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rom_and_pin_fits : AguaLPendingBlockCheck.fits None (body AguaCheckerSourceFn1438) = true.
Proof. vm_compute. reflexivity. Qed.

Definition outer f := existsb (String.eqb f)
  ["check_basis_decl";"check_block";"check_block_inds";"check_block_pass";
   "check_block_tail";"check_block_tail_rec";"check_decl";"check_decl_axiom";
   "check_decl_defn";"check_decl_opaque";"check_decl_quot";"check_decl_thm";
   "check_defn_val";"check_ind_decl";"check_opaque_val";"check_thm_val";
   "cons_block_ctors";"cons_block_inds";"cons_block_recs_push";"cons_block_recs_tf";
   "cons_sum_ctors";"install_basis_decl";"install_basis_decls";"install_decl_step";
   "install_fold_go";"install_fold_next";"install_step";"install_step_go";
   "install_value";"is_none";"is_some";"promote_new"].

Definition erec_safe f n :=
  AguaLPendingDeclSafe.supported f n ||
  AguaLPendingBlockCheck.supported f n ||
  String.eqb f "promote_new_tables" ||
  (String.eqb f "promote_vg" && Nat.eqb n 2) ||
  String.eqb f "erec_vg" ||
  (String.eqb f "and_pin_ok" && Nat.eqb n 1).

Definition safe_leaf f n := stable_clean f && erec_safe f n.

Definition action f (args : list expr) :=
  outer f ||
  safe_leaf f (List.length args) ||
  String.eqb f "env_push" ||
  (String.eqb f "promote_new_consts" && Nat.eqb (List.length args) 2) ||
  String.eqb f "check_block_rec" ||
  String.eqb f "gen_rec_check".

Fixpoint fits_outer c :=
  match c with
  | Skip | Assign _ _ | Return _ | Break | Stop _ => true
  | St64 a _ _ => Nat.eqb a 200
  | Seq a b | Ite _ a b => fits_outer a && fits_outer b
  | While _ a => fits_outer a
  | Call _ f args => action f args
  | _ => false
  end.

Definition check_outer (p : program) :=
  forallb (fun e => negb (outer (fst e)) || fits_outer (body (snd e))) p.

Lemma outer_checked : check_outer P = true.
Proof. vm_compute. reflexivity. Qed.

Lemma outer_closed p :
  check_outer p = true ->
  forall name fd, outer name = true -> lookup p name = Some fd ->
  fits_outer (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros All name fd Yes Find; [discriminate|].
  cbn [check_outer forallb fst snd] in All. apply andb_true_iff in All as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name key) eqn:Same.
  - apply String.eqb_eq in Same. subst name. injection Find as Eq. subst fd.
    rewrite Yes in Head. exact Head.
  - exact (IH Tail name fd Yes Find).
Qed.

Local Opaque AguaCheckerSourceProgram checkerTable W U add sub mul X64Words.eqb
  ld64 bound set64 exec invoke run abiFuelM.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma keep_trans a b c :
  Keep (pool a) b -> Keep (pool b) c -> Keep (pool a) c.
Proof.
  intros [SmallB ExtB] [SmallC ExtC]. split; [exact SmallC|].
  intros i v Read. exact (ExtC i v (ExtB i v Read)).
Qed.

Lemma erec_vg_keep k args s vs t :
  PoolSmall (heap s) ->
  invoke P (exec P k) "erec_vg" args s = Ok (vs,t) ->
  Keep (pool (heap s)) (heap t).
Proof.
  intros Small Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ erec_vg_code Run) as (sig & last & Body & _ & Final).
  rewrite Final.
  exact (AguaLPendingBlockKeep.all_fuel k (pool (heap s)) None (body AguaCheckerSourceFn0481)
    (State (heap s) (localsInit args)) sig last erec_vg_fits (initial _ Small) I Body).
Qed.

Lemma rom_and_pin_keep k args s vs t :
  PoolSmall (heap s) ->
  invoke P (exec P k) "rom_and_pin" args s = Ok (vs,t) ->
  Keep (pool (heap s)) (heap t).
Proof.
  intros Small Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ rom_and_pin_code Run) as (sig & last & Body & _ & Final).
  rewrite Final.
  exact (AguaLPendingBlockKeep.all_fuel k (pool (heap s)) None (body AguaCheckerSourceFn1438)
    (State (heap s) (localsInit args)) sig last rom_and_pin_fits (initial _ Small) I Body).
Qed.

Lemma stable_decl_keep k f args s vs t :
  AguaLPendingDeclSafe.stable f = true ->
  PoolSmall (heap s) ->
  invoke P (exec P k) f args s = Ok (vs,t) ->
  Keep (pool (heap s)) (heap t).
Proof.
  intros Safe Small Run.
  eapply AguaLEnvPromoteKeep.grow; [exact (initial _ Small)|exact Run|].
  change (ArrExt (AguaLPendingDecode.erecP (heap s)) (AguaLPendingDecode.erecP (heap t))).
  rewrite (AguaLPendingDeclSafe.stable_pool f k args s vs t Safe Run).
  intros j w Read. exact Read.
Qed.

Lemma and_pin_ok_keep k i s vs t :
  PoolSmall (heap s) ->
  invoke P (exec P k) "and_pin_ok" [i] s = Ok (vs,t) ->
  Keep (pool (heap s)) (heap t).
Proof.
  intros Small Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ and_pin_ok_code Run) as (sig & last & Body & _ & Final).
  destruct k as [|j]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0020 body] in Body. reduce_body Body.
  destruct (ld64 (heap s) (tier0 128) (W 0)) as [v0|err]; reduce_body Body; [|discriminate].
  destruct (X64Words.eqb v0 (W 0)); reduce_body Body; [discriminate|].
  destruct (ld64 (heap s) (tier0 67) (add (W 1) (mul (W 8) i))) as [tag|err];
    reduce_body Body; [|discriminate].
  destruct (X64Words.eqb tag (W 6)); reduce_body Body.
  - destruct (ld64 (heap s) (tier0 67) (add (W 3) (mul (W 8) i))) as [off|err];
      reduce_body Body; [|discriminate].
    destruct (ld64 (heap s) (tier0 67) (add (W 4) (mul (W 8) i))) as [cnt|err];
      reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P j "and_block_named" [off;cnt] (heap s)) as [[r1 m1]|err] eqn:C1;
      reduce_body Body; [|discriminate].
    pose proof (stable_decl_keep j "and_block_named" [off;cnt]
      (State (heap s) (localsInit [])) r1 (State m1 (localsInit [])) eq_refl Small
      (from_run _ _ _ _ _ _ C1)) as K1. cbn [heap] in K1.
    destruct (X64Words.eqb (hd (W 0) r1) (W 0)); reduce_body Body.
    { injection Body as Signal Done. subst last. rewrite Final. cbn [heap setLoc]. exact K1. }
    destruct (ld64 m1 (tier0 67) (add (W 5) (mul (W 8) i))) as [k5|err];
      reduce_body Body; [|discriminate].
    destruct (negb (X64Words.eqb k5 (W 2))); reduce_body Body.
    { injection Body as Signal Done. subst last. rewrite Final. cbn [heap setLoc]. exact K1. }
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P j "ind_block_to_erec" [i] m1) as [[r2 m2]|err] eqn:C2;
      reduce_body Body; [|discriminate].
    pose proof (AguaLPendingIndBlock.block_keep (pool m1) j i
      (State m1 (localsInit [])) r2 (State m2 (localsInit []))
      (initial m1 (proj1 K1)) (from_run _ _ _ _ _ _ C2)) as K2. cbn [heap] in K2.
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P j "er_to_iw" [hd (W 0) r2;hd (W 0) (tl r2)] m2) as [[r3 m3]|err] eqn:C3;
      reduce_body Body; [|discriminate].
    pose proof (stable_decl_keep j "er_to_iw" [hd (W 0) r2;hd (W 0) (tl r2)]
      (State m2 (localsInit [])) r3 (State m3 (localsInit [])) eq_refl (proj1 K2)
      (from_run _ _ _ _ _ _ C3)) as K3. cbn [heap] in K3.
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P j "rom_and_pin" [] m3) as [[r4 m4]|err] eqn:C4;
      reduce_body Body; [|discriminate].
    pose proof (rom_and_pin_keep j [] (State m3 (localsInit [])) r4 (State m4 (localsInit []))
      (proj1 K3) (from_run _ _ _ _ _ _ C4)) as K4. cbn [heap] in K4.
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run P j "canon_eq_list"
      [hd (W 0) r3;hd (W 0) (tl r3);hd (W 0) r4;hd (W 0) (tl r4)] m4) as [[r5 m5]|err] eqn:C5;
      reduce_body Body; [|discriminate].
    pose proof (stable_decl_keep j "canon_eq_list"
      [hd (W 0) r3;hd (W 0) (tl r3);hd (W 0) r4;hd (W 0) (tl r4)]
      (State m4 (localsInit [])) r5 (State m5 (localsInit [])) eq_refl (proj1 K4)
      (from_run _ _ _ _ _ _ C5)) as K5. cbn [heap] in K5.
    injection Body as Signal Done. subst last. rewrite Final. cbn [heap setLoc].
    exact (keep_trans _ _ _ K1 (keep_trans _ _ _ K2 (keep_trans _ _ _ K3 (keep_trans _ _ _ K4 K5)))).
  - destruct (ld64 (heap s) (tier0 67) (add (W 2) (mul (W 8) i))) as [v2|err];
      reduce_body Body; [|discriminate].
    destruct (ld64 (heap s) (tier0 128) (W 12)) as [p12|err]; reduce_body Body; [|discriminate].
    match type of Body with
    | context [X64Words.eqb ?a p12] => destruct (X64Words.eqb a p12); reduce_body Body
    end.
    { injection Body as Signal Done. subst last. rewrite Final. cbn [heap setLoc]. exact (initial _ Small). }
    destruct (ld64 (heap s) (tier0 128) (W 49)) as [p49|err]; reduce_body Body; [|discriminate].
    match type of Body with
    | context [X64Words.eqb ?a p49] => destruct (X64Words.eqb a p49); reduce_body Body
    end.
    { injection Body as Signal Done. subst last. rewrite Final. cbn [heap setLoc]. exact (initial _ Small). }
    destruct (ld64 (heap s) (tier0 128) (W 50)) as [p50|err]; reduce_body Body; [|discriminate].
    match type of Body with
    | context [X64Words.eqb ?a p50] => destruct (X64Words.eqb a p50); reduce_body Body
    end;
      injection Body as Signal Done; subst last; rewrite Final; cbn [heap setLoc]; exact (initial _ Small).
Qed.

Lemma erec_safe_keep k f args s vs t :
  erec_safe f (List.length args) = true ->
  PoolSmall (heap s) ->
  invoke P (exec P k) f args s = Ok (vs,t) ->
  Keep (pool (heap s)) (heap t).
Proof.
  intros Safe Small Run. unfold erec_safe in Safe.
  apply orb_true_iff in Safe as [Safe|AndPin].
  2: { apply andb_true_iff in AndPin as [Name Len]. apply String.eqb_eq in Name. subst f.
       destruct args as [|i [|x xs]]; try discriminate Len.
       exact (and_pin_ok_keep k i s vs t Small Run). }
  apply orb_true_iff in Safe as [Safe|ErecVg].
  2: { apply String.eqb_eq in ErecVg. subst f. exact (erec_vg_keep k args s vs t Small Run). }
  apply orb_true_iff in Safe as [Safe|PromVg].
  2: { apply andb_true_iff in PromVg as [Name Len]. apply String.eqb_eq in Name. subst f.
       destruct args as [|g [|vis [|x xs]]]; try discriminate Len.
       pose proof (proj1 (AguaLEnvPromoteVg.invocation k g vis s vs t Small Run)) as Ext.
       exact (AguaLEnvPromoteKeep.grow (pool (heap s)) k "promote_vg" [g;vis] s vs t
         (initial _ Small) Run Ext). }
  apply orb_true_iff in Safe as [Safe|PromTables].
  2: { apply String.eqb_eq in PromTables. subst f.
       exact (AguaLEnvPromoteFlow.walks _ _ _ AguaLEnvPromoteNew.driver_check
         AguaLEnvPromoteNew.record_handles (pool (heap s)) k "promote_new_tables" args s vs t
         eq_refl (initial _ Small) Run). }
  apply orb_true_iff in Safe as [Decl|Block].
  - exact (AguaLPendingRuleDeclKeep.calls (pool (heap s)) k f args s vs t
      (AguaLPendingRuleDeclKeep.all_fuel k) Decl (initial _ Small) Run).
  - exact (AguaLPendingBlockKeep.calls (pool (heap s)) k f args s vs t
      (AguaLPendingBlockKeep.all_fuel k) Block (initial _ Small) Run).
Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation Live := AguaLPendingRuleBanks.Live.
Local Notation Published := (AguaLPendingRuleRecursor.Published input pins).
Local Notation Stack := (AguaLPendingRuleIndexListStack.Stack input pins).
Local Notation small := AguaLPendingRuleHistoryAllocation.reached.

Definition Inv m := Live m /\ Published m /\ Stack m.

Lemma leaf_preserves k f args s vs t :
  safe_leaf f (List.length args) = true ->
  PoolSmall (heap s) ->
  invoke P (exec P k) f args s = Ok (vs,t) ->
  Inv (heap s) -> Inv (heap t).
Proof.
  intros Safe Small Call [Live0 [Pub0 Stack0]].
  unfold safe_leaf in Safe. apply andb_true_iff in Safe as [Clean Erec].
  pose proof (erec_safe_keep k f args s vs t Erec Small Call) as Kept.
  pose proof (as_run k f args s vs t Call) as Run.
  unfold stable_clean in Clean.
  apply andb_true_iff in Clean as [NoList BankSafe].
  destruct (AguaLPendingRuleRestoreStack.stable_clean_same k f args (heap s) vs (heap t)
    ltac:(unfold stable_clean; rewrite NoList, BankSafe; reflexivity) Run) as [CountEq SlotsEq].
  destruct (AguaLPendingRuleBanks.transport input pins (heap s) (heap t) Kept
    (AguaLPendingRuleRestoreBridgeBanks.earlier k f args (heap s) vs (heap t) BankSafe Run)
    Live0 Pub0) as [Live1 Pub1].
  refine (conj Live1 (conj Pub1 _)).
  exact (AguaLPendingRuleRestoreStack.transport_stack input pins (heap s) (heap t)
    Kept ltac:(rewrite CountEq; lia) SlotsEq Stack0).
Qed.

Lemma iw_store_preserves m j v :
  PoolSmall m -> Inv m -> Inv (set64 m (tier0 200) j v).
Proof.
  intros Small [Live0 [Pub0 Stack0]].
  assert (Kept : Keep (pool m) (set64 m (tier0 200) j v)).
  { split.
    - unfold PoolSmall. rewrite size_set64. exact Small.
    - unfold pool, AguaLEnvRecReadback.active.
      rewrite read_word_set64_other by discriminate.
      rewrite AguaLArenaWriteRecord.words_set64_other by discriminate.
      intros i w Read. exact Read. }
  assert (Outside : ~ In 200%nat AguaLPendingNameFrame.banks)
    by (cbn [AguaLPendingNameFrame.banks In]; intuition discriminate).
  assert (Earlier : forall q, Row (set64 m (tier0 200) j v) q -> Row m q).
  { intros q Here. exact (proj1 (AguaLPendingRuleBanks.extra m 200 j v q Outside) Here). }
  destruct (AguaLPendingRuleBanks.transport input pins m (set64 m (tier0 200) j v)
    Kept Earlier Live0 Pub0) as [Live1 Pub1].
  refine (conj Live1 (conj Pub1 _)).
  apply (AguaLPendingRuleRestoreStack.transport_stack input pins m (set64 m (tier0 200) j v) Kept).
  - unfold count. rewrite read_word_set64_other by discriminate. lia.
  - exact (AguaLArenaWriteRecord.words_set64_other m (tier0 200) slot j v ltac:(discriminate)).
  - exact Stack0.
Qed.

Definition Sound n :=
  forall c owner s r t,
    fits_outer c = true ->
    At owner n c s ->
    Inv (heap s) ->
    exec P n c s = Ok (r,t) ->
    Inv (heap t).

Local Transparent invoke.
Lemma dispatch k owner outputs f args s values replies t :
  Sound k -> action f args = true ->
  At owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Inv (heap s) -> Inv (heap t).
Proof.
  intros IH Act Path Args Call Good.
  unfold action in Act.
  apply orb_true_iff in Act as [Act|GenRec].
  2: { apply String.eqb_eq in GenRec. subst f.
       destruct Good as [L [P0 St]].
       exact (AguaLPendingRuleRestoreStack.reached input pins owner k outputs "gen_rec_check"
         args s values replies t Path (or_introl eq_refl) Call L P0 St). }
  apply orb_true_iff in Act as [Act|BlockRec].
  2: { apply String.eqb_eq in BlockRec. subst f.
       destruct Good as [L [P0 St]].
       exact (AguaLPendingRuleRestoreStack.reached input pins owner k outputs "check_block_rec"
         args s values replies t Path (or_intror eq_refl) Call L P0 St). }
  apply orb_true_iff in Act as [Act|PromConsts].
  2: { apply andb_true_iff in PromConsts as [Name Len]. apply String.eqb_eq in Name. subst f.
       rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Len.
       destruct values as [|n [|stamp [|x xs]]]; try discriminate Len.
       destruct Good as [L [P0 St]].
       exact (AguaLPendingRulePromoteConsts.reached input pins owner k outputs args s n stamp
         replies t Path Args Call L P0 St). }
  apply orb_true_iff in Act as [Act|Push].
  2: { apply String.eqb_eq in Push. subst f.
       destruct Good as [L [P0 St]].
       exact (AguaLPendingRuleIndexListStack.reached_push input pins owner k outputs args s
         values replies t Path Args Call L P0 St). }
  apply orb_true_iff in Act as [Outer|Leaf].
  - unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
    destruct (bind_ok Call) as [[flag last] [Body Done]].
    injection Done as Replies Final. subst t.
    exact (IH (body fd) f _ _ _ (outer_closed _ outer_checked f fd Outer Lookup)
      (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) Good Body).
  - rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Leaf.
    exact (leaf_preserves k f values s replies t Leaf (small _ _ _ _ _ _ Path) Call Good).
Qed.
Local Opaque invoke.

Lemma next k :
  (forall j, (j < Datatypes.S k)%nat -> Sound j) ->
  Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros owner s r t Safe Path Good Run;
    cbn [fits_outer] in Safe; try discriminate Safe;
    rewrite exec_unroll in Run; cbn [step] in Run.
  - injection Run as Signal Last. subst t. exact Good.
  - destruct (bind_ok Run) as [v [_ Done]]. injection Done as Signal Last. subst t. exact Good.
  - apply Nat.eqb_eq in Safe. subst a.
    destruct (bind_ok Run) as [idx [_ Rest]]. destruct (bind_ok Rest) as [val [_ Done]].
    destruct (bound idx (words (heap s) (tier0 200))); [|discriminate].
    injection Done as Signal Last. subst t. cbn [heap].
    exact (iw_store_preserves (heap s) idx val (small _ _ _ _ _ _ Path) Good).
  - apply andb_true_iff in Safe as [A B].
    destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : Inv (heap mid)).
    { apply (IHc owner s flag mid A (@First _ _ _ _ _ _ _ _ _ Path) Good).
      rewrite exec_unroll. exact Prefix. }
    destruct flag.
    + apply (IHd owner mid r t B (@Second _ _ _ _ _ _ _ _ _ _ Path Prefix) After).
      rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - apply andb_true_iff in Safe as [A B].
    destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    destruct value.
    + apply (IHc owner s r t A Chosen Good). rewrite exec_unroll. exact Result.
    + apply (IHd owner s r t B Chosen Good). rewrite exec_unroll. exact Result.
  - destruct (bind_ok Run) as [value [Condition Result]].
    destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Inv (heap mid)).
      { apply (IHc owner s flag mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) Good).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (IH k ltac:(lia) (While b c) owner mid r t Safe
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) After Rest).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. exact Good.
  - injection Run as Signal Last. subst t. exact Good.
  - destruct (bind_ok Run) as [vs [_ Done]]. injection Done as Signal Last. subst t. exact Good.
  - destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Done]].
    injection Done as Signal Last. subst t. rewrite setLocs_heap.
    exact (dispatch k owner xs f args s values replies mid (IH k ltac:(lia)) Safe Path Args Call Good).
  - destruct (bind_ok Run) as [v [_ Impossible]]. discriminate.
Qed.

Lemma sound : forall k, Sound k.
Proof.
  intro k. induction k as [k IH] using lt_wf_ind.
  destruct k as [|j].
  - intros c owner s r t _ _ _ Run. rewrite exec_zero in Run. discriminate.
  - exact (next j IH).
Qed.

Definition EmptyState m := (forall p, ~ Row m p) /\ count m = W 0.

Lemma empty_loaded : EmptyState (loaded input pins).
Proof.
  split.
  - intros p (a & h & stamp & A & Read & LiveStamp & Ptr).
    apply LiveStamp. rewrite <- (front_id_ld64 _ _ _ _ Read).
    unfold loaded, AguaLAbiInitialHeap.initialHeap, readWord.
    apply AguaLPresizeLoaded.load_heap_zero.
  - unfold count, loaded, AguaLAbiInitialHeap.initialHeap, readWord.
    apply AguaLPresizeLoaded.load_heap_zero.
Qed.

Lemma empty_to_inv m : EmptyState m -> Inv m.
Proof.
  intros [NoRows ZeroCount]. split.
  - intros p Here. contradiction (NoRows p Here).
  - split.
    + intros p [Here _]. contradiction (NoRows p Here).
    + intros i p Inside Read.
      assert (Z0 : U (W 0) = 0) by (rewrite U_W; reflexivity).
      rewrite ZeroCount, Z0 in Inside. pose proof (U_range i). lia.
Qed.

Lemma prefix_step k f args m vs t :
  stable_clean f = true ->
  run P k f args m = Ok (vs,t) ->
  EmptyState m -> EmptyState t.
Proof.
  intros Clean Run [NoRows ZeroCount].
  pose proof Clean as CleanCopy. unfold stable_clean in CleanCopy.
  apply andb_true_iff in CleanCopy as [_ BankSafe].
  destruct (AguaLPendingRuleRestoreStack.stable_clean_same k f args m vs t Clean Run)
    as [CountEq _].
  split.
  - intros p Here.
    exact (NoRows p (AguaLPendingRuleRestoreBridgeBanks.earlier k f args m vs t BankSafe Run p Here)).
  - rewrite CountEq. exact ZeroCount.
Qed.

Lemma readable_67 k x rest s r t :
  step P (exec P k) (Seq (Assign x (Ld64 67 (Const (W 0)))) rest) s = Ok (r,t) ->
  exists v, ld64 (heap s) (tier0 67) (W 0) = Ok v.
Proof.
  cbn [step evalE bind]. destruct (ld64 (heap s) (tier0 67) (W 0)) as [v|err].
  - intros _. exists v. reflexivity.
  - discriminate.
Qed.

Local Notation take := (AguaLPendingRuleRomCi.call input pins).

Lemma seq_normal k ca cb st0 r1 u1 mid1 :
  step P (exec P k) (Seq ca cb) st0 = Ok (r1, u1) ->
  step P (exec P k) ca st0 = Ok (Normal, mid1) ->
  step P (exec P k) cb mid1 = Ok (r1, u1).
Proof.
  intros H Ha. cbn [step] in H. rewrite Ha in H. exact H.
Qed.

Lemma seq_returned k ca cb st0 r1 u1 vs mid1 :
  step P (exec P k) (Seq ca cb) st0 = Ok (r1, u1) ->
  step P (exec P k) ca st0 = Ok (Returned vs, mid1) ->
  u1 = mid1.
Proof.
  intros H Ha. cbn [step] in H. rewrite Ha in H.
  cbn [bind] in H. injection H as _ Eq. symmetry. exact Eq.
Qed.

Theorem check_a_preserves vs t :
  invoke P (exec P abiFuelM) "check_a" [W 0] (State (loaded input pins) (localsInit [])) = Ok (vs,t) ->
  Inv (heap t).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_a_code Run) as (sig & last & Body & _ & Final).
  destruct abiFuelM as [|k] eqn:Fuel; [rewrite exec_zero in Body; discriminate|].
  assert (Site0 : At "check_a" (Datatypes.S k) (body AguaCheckerSourceFn0174)
    (State (loaded input pins) (localsInit [W 0]))).
  { rewrite <- Fuel. exact (@Begin "check_a" abiFuelM [W 0] (loaded input pins)
      AguaCheckerSourceFn0174 check_a_code). }
  rewrite exec_unroll in Body.
  cbn [body AguaCheckerSourceFn0174] in Site0, Body.
  rewrite Final. cbn [heap].
  assert (E0 : EmptyState (heap (State (loaded input pins) (localsInit [W 0]))))
    by exact empty_loaded.
  Local Ltac step_prefix Site Body Empty name :=
    let args := fresh "args" in let vs := fresh "vs" in let u := fresh "u" in
    let Args := fresh "Args" in let Call := fresh "Call" in
    let Next := fresh "Next" in let Tail := fresh "Tail" in
    let Empty' := fresh "Empty" in
    destruct (take _ _ _ _ _ _ _ _ _ Site Body) as (args & vs & u & Args & Call & Next & Tail);
    pose proof (prefix_step _ name args _ vs u eq_refl Call Empty) as Empty';
    clear Site Body Empty Args Call;
    rename Next into Site; rename Tail into Body; rename Empty' into Empty.
  step_prefix Site0 Body E0 "cap_check".
  step_prefix Site0 Body E0 "pb_check".
  step_prefix Site0 Body E0 "presize_tables".
  step_prefix Site0 Body E0 "intern_reserved_pins".
  step_prefix Site0 Body E0 "builtin_prelude".
  step_prefix Site0 Body E0 "front_run".
  (* Handle the early-return Ite on front_run result *)
  match type of Body with
  | step _ _ (Seq (Ite (Compare Ne (Var 1) (Const (W 0))) (Return [Const (W 1)]) Skip) _) ?st = _ =>
      destruct (negb (X64Words.eqb (locals st 1) (W 0))) eqn:FrontErr
  end.
  - match type of Body with
    | step _ _ (Seq ?branch _) ?st = _ =>
        assert (FrontRet : step P (exec P k) branch st = Ok (Returned [W 1], st)) by
          (cbn [step evalC evalCmp evalE evalArgs bind]; rewrite FrontErr; reflexivity)
    end.
    pose proof (seq_returned k _ _ _ _ _ _ _ Body FrontRet) as Done.
    subst last. exact (empty_to_inv _ E0).
  - match type of Body with
    | step _ _ (Seq ?branch _) ?st = _ =>
        assert (FrontSkip : step P (exec P k) branch st = Ok (Normal, st)) by
          (cbn [step evalC evalCmp evalE bind]; rewrite FrontErr; reflexivity)
    end.
    pose proof (@Second _ _ _ _ _ _ _ _ _ _ Site0 FrontSkip) as Site1.
    pose proof (seq_normal k _ _ _ _ _ _ Body FrontSkip) as Body1.
    clear Site0 Body FrontSkip FrontErr.
    rename Body1 into Body.
    step_prefix Site1 Body E0 "prepare_prelude".
    step_prefix Site1 Body E0 "intern_all_pins".
    (* Assign 3 (Ld64 67 (Const (W 0))) *)
    destruct (readable_67 _ _ _ _ _ _ Body) as [lim ReadLim].
    destruct (AguaLPendingRuleRomCi.assign input pins "check_a" k _ _ _ _ _ _ lim
      Site1 Body ReadLim) as [Site2 Body2].
    clear Site1 Body ReadLim.
    (* install_fold_go *)
    destruct (take _ _ _ _ _ _ _ _ _ Site2 Body2)
      as (fargs & fvs & fu & FArgs & FCall & Site3 & Body3).
    assert (FoldInv : Inv fu).
    { pose proof (empty_to_inv _ E0) as StartInv.
      pose proof (@Descend _ _ _ _ _ _ _ _ _ _ fargs AguaCheckerSourceFn0800
        (@First _ _ _ _ _ _ _ _ _ Site2) FArgs fold_code) as FoldSite.
      destruct (@invoke_body _ _ _ _ _ _ _ _ fold_code (from_run _ _ _ _ _ _ FCall))
        as (fsig & flast & FBody & _ & FFinal).
      apply (f_equal heap) in FFinal. cbn [heap] in FFinal. rewrite FFinal.
      exact (sound k (body AguaCheckerSourceFn0800) "install_fold_go" _ fsig flast
        (outer_closed _ outer_checked "install_fold_go" AguaCheckerSourceFn0800 eq_refl fold_code)
        FoldSite StartInv FBody). }
    (* par_compact *)
    destruct (take _ _ _ _ _ _ _ _ _ Site3 Body3)
      as (pargs & pvs & pu & PArgs & PCall & Site4 & Body4).
    cbn [evalArgs evalE bind] in PArgs. injection PArgs as EqP. subst pargs.
    assert (CompactInv : Inv pu).
    { exact (leaf_preserves k "par_compact" _
        (State fu (localsInit [])) pvs (State pu (localsInit []))
        eq_refl (small _ _ _ _ _ _ Site3) (from_run _ _ _ _ _ _ PCall) FoldInv). }
    cbn [step evalArgs evalE evalBin bind setLocs setLoc heap] in Body4.
    destruct (ld64 pu (tier0 1) (W 130)); cbn [bind] in Body4; [|discriminate].
    injection Body4 as _ Done. subst last. cbn [heap setLocs setLoc]. exact CompactInv.
Qed.

Theorem handoff_invariant m n :
  Handoff input pins m n ->
  Live m /\ Published m /\ Stack m.
Proof.
  intros [Phase _].
  unfold phaseA in Phase.
  exact (check_a_preserves _ (State m (localsInit []))
    (from_run abiFuelM "check_a" [W 0] (loaded input pins) _ m Phase)).
Qed.

Theorem worker_effects_without_published m n last j pc v g k s t f base graph :
  Z.of_nat (List.length input) < halfModulus ->
  Handoff input pins m n ->
  AguaLPendingVisits.Visit m n last j pc v g k s t ->
  AguaLPendingWorkerOrder.Ordered k v g (AguaLPendingDecode.vg pc) (heap s) (heap t) f ->
  AguaLPendingGraphState.Observed graph (AguaLIwReset.iwResetMemory (heap s)) ->
  AguaLPendingMissEffects.Tables (AguaLIwReset.iwResetMemory (heap s)) ->
  AguaLPendingExprRows.Sorts (AguaLIwReset.iwResetMemory (heap s)) ->
  AguaLPendingNameHeaders.Headers (AguaLIwReset.iwResetMemory (heap s)) ->
  AguaLPendingParamNamesSources.Inputs input pins ->
  AguaLPendingLocalCalls.Effects "infer" (AguaLPendingWorkerOrder.inner f)
    [W 0;v;W 0;AguaLPendingValueCalls.type_word (AguaLPendingDecode.vg pc)]
    (AguaLIwReset.iwResetMemory (heap s)) base /\
  AguaLPendingLocalCalls.Effects "whnf" (AguaLPendingWorkerOrder.depth f)
    [W 0;v;W 0;AguaLPendingValueCalls.head_word (AguaLPendingWorkerOrder.types f)]
    (AguaLPendingWorkerOrder.inferred f) base.
Proof.
  intros Small Hand Event Order Seen Effects Sort Name Param.
  exact (AguaLPendingRuleRecursorResolved.both input pins m n last j pc v g k s t f base graph
    Small Hand Event Order Seen Effects Sort Name Param
    (proj1 (proj2 (handoff_invariant m n Hand)))).
Qed.

End Loaded.
End AguaLPendingRuleHandoff.
Print Assumptions ConLeche.AguaLPendingRuleHandoff.AguaLPendingRuleHandoff.outer_checked
  ConLeche.AguaLPendingRuleHandoff.AguaLPendingRuleHandoff.erec_vg_keep
  ConLeche.AguaLPendingRuleHandoff.AguaLPendingRuleHandoff.rom_and_pin_keep
  ConLeche.AguaLPendingRuleHandoff.AguaLPendingRuleHandoff.and_pin_ok_keep
  ConLeche.AguaLPendingRuleHandoff.AguaLPendingRuleHandoff.check_a_preserves
  ConLeche.AguaLPendingRuleHandoff.AguaLPendingRuleHandoff.handoff_invariant
  ConLeche.AguaLPendingRuleHandoff.AguaLPendingRuleHandoff.worker_effects_without_published.
