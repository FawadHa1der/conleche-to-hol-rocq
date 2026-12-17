(** A successful env_push installs a live pointer. Every other
    live pointer already belonged to some live pair. This implication
    compares actual memory, including repeated updates to the same key.
    It does not require injectivity of the hash. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLArenaPoolReadback
  AguaLFrontIdGet AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteKeep
  AguaLPendingRuleHistories
  AguaLPendingRuleRecursor AguaLPendingNameFields
  AguaLPendingNameFrame AguaLPendingRuleCopies AguaLPendingBlockPush AguaLPendingBlockKeep
  AguaLPendingBlockCheck AguaLPendingEnvPush AguaLPendingTempListScratchIwParam
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLAbiInitialHeap AguaLPresizeLoaded AguaCheckerSourcePart010 AguaCheckerSourcePart014.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLArenaPoolReadback
  AguaLFrontIdGet AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLPendingRuleHistoryWindow
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleBanks.
Local Notation P := AguaCheckerSourceProgram.

Lemma set_code : lookup P "env_row_set" = Some AguaCheckerSourceFn0458.
Proof. reflexivity. Qed.
Local Notation pool := AguaLEnvRecReadback.active.
Local Notation Banks := AguaLPendingNameFrame.banks.
Local Notation Row := AguaLPendingNameFields.Row.
Local Notation ix := AguaLPendingNameFields.offset.
Definition Update m t p :=
  Row t p /\ forall q, Row t q -> q = p \/ Row m q.

(** The shift produces an even index. The adjacent pointer still fits
    when the stamp occupies the largest possible even index. *)
Local Opaque W U add set64.
Lemma even h : exists j, U (ix h) = 2*j.
Proof.
  set (x := U (evalBin BAnd h (W 1140850687))).
  exists (x - 9223372036854775808 * ((x*2) / wordModulus)).
  change (U (ix h)) with (U (W (Z.shiftl x (U (W 1) mod 64)))).
  rewrite one_unsigned,U_W. change (1 mod 64) with 1.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
  pose proof (Z.div_mod (x*2) wordModulus ltac:(unfold wordModulus;lia)).
  unfold wordModulus in *. lia.
Qed.
Lemma adjacent h : U (add (ix h) (W 1)) = U (ix h) + 1.
Proof.
  rewrite add_unsigned,one_unsigned. apply Z.mod_small.
  pose proof (U_range (ix h)). destruct (even h) as [j Eq]. unfold wordModulus in *. lia.
Qed.
Lemma apart h j : add (ix h) (W 1) <> ix j.
Proof.
  intro Eq. apply (f_equal U) in Eq. rewrite adjacent in Eq.
  destruct (even h) as [x A]. destruct (even j) as [y B]. lia.
Qed.
Lemma pairs h j : ix h <> ix j -> add (ix h) (W 1) <> add (ix j) (W 1).
Proof.
  intros Distinct Eq. apply (f_equal U) in Eq. rewrite !adjacent in Eq.
  apply Distinct. apply U_injective. lia.
Qed.
Lemma at_write m a i v :
  bound i (words m a) = true -> ld64 (set64 m a i v) a i = Ok v.
Proof.
  intro Inside. apply AguaLPendingRuleCopies.checked_word; [|exact (read_word_here _ _ _ _ Inside)].
  rewrite size_set64. unfold bound in Inside. now apply Z.ltb_lt in Inside.
Qed.
Lemma earlier m a i v j w :
  i <> j -> ld64 (set64 m a i v) a j = Ok w -> ld64 m a j = Ok w.
Proof.
  intros Other Read. apply AguaLPendingRuleCopies.checked_word.
  - pose proof (@ld64_bound _ _ _ _ Read) as Inside. rewrite size_set64 in Inside.
    exact Inside.
  - pose proof (front_id_ld64 _ _ _ _ Read) as Value.
    now rewrite read_word_set64_index in Value by exact Other.
Qed.
Lemma later m a i v j w :
  i <> j -> ld64 m a j = Ok w -> ld64 (set64 m a i v) a j = Ok w.
Proof.
  intros Other Read. apply AguaLPendingRuleCopies.checked_word.
  - rewrite size_set64. exact (@ld64_bound _ _ _ _ Read).
  - rewrite read_word_set64_index by exact Other. exact (front_id_ld64 _ _ _ _ Read).
Qed.
Lemma separate m a i v b j :
  b <> a -> ld64 (set64 m (tier0 a) i v) (tier0 b) j = ld64 m (tier0 b) j.
Proof.
  intro Other. unfold ld64. rewrite words_set64_other;[reflexivity|].
  intro E. apply Other. exact (f_equal arr E).
Qed.
Lemma overwrite m a h stamp p :
  In a Banks -> stamp <> W 0 ->
  bound (ix h) (words m (tier0 a)) = true ->
  bound (add (ix h) (W 1)) (words (set64 m (tier0 a) (ix h) stamp) (tier0 a)) = true ->
  Update m (set64 (set64 m (tier0 a) (ix h) stamp) (tier0 a) (add (ix h) (W 1)) p) p.
Proof.
  intros A Live First Second. split.
  - exists a,h,stamp. split;[exact A|]. split.
    + apply later;[apply apart|apply at_write;exact First].
    + split;[exact Live|apply at_write;exact Second].
  - intros q (b & j & old & B & Have & Pos & Read).
    destruct (Nat.eq_dec b a) as [SameBank|Other].
    + subst b. destruct (X64Words.eqb (ix h) (ix j)) eqn:Equal.
      * left. apply X64Words.eqb_spec in Equal.
        rewrite <- Equal in Read.
        pose proof (at_write _ _ _ p Second) as Here. congruence.
      * right. apply X64Words.eqb_false in Equal.
        exists a,j,old. split;[exact B|]. split.
        -- apply (earlier _ _ _ stamp _ _ Equal).
           exact (earlier _ _ _ p _ _ (apart h j) Have).
        -- split;[exact Pos|]. apply (earlier _ _ (ix h) stamp).
           ++ intro E. apply (apart j h). symmetry. exact E.
           ++ exact (earlier _ _ _ p _ _ (pairs h j Equal) Read).
    + right. rewrite !separate in Have by exact Other. rewrite !separate in Read by exact Other.
      exists b,j,old. exact (conj B (conj Have (conj Pos Read))).
Qed.

Lemma extra m a i v p :
  ~ In a Banks -> (Row (set64 m (tier0 a) i v) p <-> Row m p).
Proof.
  intro Outside. split.
  - intros (b & j & old & B & Have & Pos & Read).
    assert (Other : b <> a) by (intro E;subst b;contradiction).
    rewrite separate in Have by exact Other. rewrite separate in Read by exact Other.
    exists b,j,old. exact (conj B (conj Have (conj Pos Read))).
  - intros (b & j & old & B & Have & Pos & Read).
    assert (Other : b <> a) by (intro E;subst b;contradiction).
    exists b,j,old. rewrite !separate by exact Other. exact (conj B (conj Have (conj Pos Read))).
Qed.
Lemma post m t a i v p :
  ~ In a Banks -> Update m t p -> Update m (set64 t (tier0 a) i v) p.
Proof.
  intros Outside [Here Others]. split.
  - apply (proj2 (extra _ _ _ _ _ Outside)). exact Here.
  - intros q Row0. apply Others. exact (proj1 (extra _ _ _ _ _ Outside) Row0).
Qed.
Lemma index m mid t p : AguaLPendingNameFrame.Frame m mid ->
  Update mid t p -> Update m t p.
Proof.
  intros Frame0 [Here Others]. split;[exact Here|]. intros q Live.
  destruct (Others q Live) as [New|Old];[left;exact New|].
  right. exact (AguaLPendingNameFields.row_transfer _ _ _ Frame0 Old).
Qed.

Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb ld64 bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Lemma install fuel h stamp p m vs t :
  stamp <> W 0 ->
  run P fuel "env_row_set" [h;stamp;p] m = Ok (vs,t) ->
  Update m t p.
Proof.
  intros Live Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ set_code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0458 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "env_ix" [h] m) as [[values mid]|err] eqn:Index;
    reduce_body Body;[|discriminate].
  apply (index m mid t p (AguaLPendingNameFrame.call k "env_ix" [h] m values mid eq_refl Index)).
  rewrite (AguaLPendingNameFields.ix _ _ _ _ _ Index) in Body.
  repeat match type of Body with
  | context [if X64Words.eqb ?x ?y then _ else _] =>
      destruct (X64Words.eqb x y);reduce_body Body
  end;try discriminate Body.
  all: repeat match type of Body with
  | context [if bound ?i ?xs then _ else _] =>
      let Slot := fresh "Slot" in
      destruct (bound i xs) eqn:Slot;reduce_body Body;[|discriminate Body]
  end.
  all: injection Body as Signal Done;subst last;
    pose proof (f_equal heap Final) as End;cbn [heap setHeap] in End;rewrite End;
    apply overwrite;[cbn [AguaLPendingNameFrame.banks In];auto 8|exact Live|assumption|assumption].
Qed.
Theorem push fuel v p m vs t :
  run P fuel "env_push" [v;p] m = Ok (vs,t) ->
  Update m t p.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingEnvPush.lookup_push
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0455 body] in Body. reduce_body Body.
  destruct (X64Words.eqb (add v (W 1)) (W 0)) eqn:Guard; reduce_body Body; [discriminate|].
  destruct (U (W 4294967295) <? U p);reduce_body Body;[discriminate|].
  destruct (ld64 m (tier0 136) (add p (W 1))) as [key|err];reduce_body Body;[|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "env_row_set" [key;add v (W 1);p] m) as [[ret after]|err] eqn:Rows;
    reduce_body Body;[|discriminate].
  destruct (ld64 after (tier0 1) (W 128)) as [top|err];reduce_body Body;[|discriminate].
  destruct (X64Words.eqb (add top (W 1)) (W 0));reduce_body Body;[discriminate|].
  repeat match type of Body with
  | context [if bound ?i ?xs then _ else _] =>
      destruct (bound i xs);reduce_body Body;[|discriminate Body]
  end.
  injection Body as Signal Done. subst last.
  pose proof (f_equal heap Final) as End. cbn [heap setHeap] in End. rewrite End.
  apply post;[cbn [AguaLPendingNameFrame.banks In];intuition discriminate|].
  apply post;[cbn [AguaLPendingNameFrame.banks In];intuition discriminate|].
  exact (install k key _ _ _ _ _ (proj1 (X64Words.eqb_false _ _) Guard) Rows).
Qed.

Lemma read_kept m t q v :
  Keep (pool m) t -> U q < span m ->
  (ld64 m (tier0 136) q = Ok v <-> ld64 t (tier0 136) q = Ok v).
Proof.
  intros Kept Inside. destruct (kept m t 0 0 Kept) as [Grew At].
  specialize (At q Inside ltac:(lia)). split.
  - intro Read. apply AguaLPendingRuleCopies.allocated_word;[lia|].
    rewrite At. exact (front_id_ld64 _ _ _ _ Read).
  - intro Read. apply AguaLPendingRuleCopies.allocated_word;[lia|].
    rewrite <- At. exact (front_id_ld64 _ _ _ _ Read).
Qed.
Lemma block k f args m vs t :
  AguaLPendingBlockCheck.supported f (List.length args) = true ->
  PoolSmall m -> run P k f args m = Ok (vs,t) -> Keep (pool m) t.
Proof.
  intros Supported Small Run.
  exact (AguaLPendingBlockKeep.calls (pool m) k f args (State m (localsInit [])) vs
    (State t (localsInit [])) (AguaLPendingBlockKeep.all_fuel k) Supported
    (AguaLPendingRuleRecursor.initial m Small) (from_run _ _ _ _ _ _ Run)).
Qed.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation Sources := (AguaLPendingRuleCopies.Sources input pins).
Local Notation Trace := (AguaLPendingRuleRecursor.Trace input pins).
Local Notation Published := (AguaLPendingRuleRecursor.Published input pins).
Definition Pushed m t :=
  Keep (pool m) t /\ exists p,
    Update m t p /\ U p + 9 <= span t /\ ld64 t (tier0 136) p = Ok (W 5) /\ Trace t p.
Definition Live m := forall p, Row m p -> U p < span m.


Lemma start : Live (loaded input pins) /\ Published (loaded input pins).
Proof.
  assert (Missing : forall p, ~ Row (loaded input pins) p).
  { intros p (a & h & stamp & A & Read & LiveStamp & Ptr).
    apply LiveStamp. rewrite <- (front_id_ld64 _ _ _ _ Read).
    unfold loaded,AguaLAbiInitialHeap.initialHeap,readWord.
    apply AguaLPresizeLoaded.load_heap_zero. }
  split.
  - intros p Found. contradiction (Missing p Found).
  - intros p [Found Tag]. contradiction (Missing p Found).
Qed.

(** This transport also covers erasing rows. New live pointers need
    their own proof, whereas deleting or retaining a row does not. *)
Lemma transport m t :
  Keep (pool m) t ->
  (forall p, Row t p -> Row m p) ->
  Live m -> Published m -> Live t /\ Published t.
Proof.
  intros Prior Earlier Valid Initial.
  pose proof (proj1 (kept m t 0 0 Prior)) as Grew. split.
  - intros q Current. pose proof (Valid q (Earlier q Current)). lia.
  - intros q [Current Selected]. pose proof (Earlier q Current) as Old.
    pose proof (proj2 (read_kept m t q (W 5) Prior (Valid q Old)) Selected) as Was.
    exact (AguaLPendingRuleRecursor.Kept input pins m q t (Initial q (conj Old Was)) Prior).
Qed.

(** Preserve the whole invariant across the one insertion. Non-recursor
    rows participate only through their allocated tag. *)
Theorem preserve m t :
  Pushed m t -> Live m -> Published m -> Live t /\ Published t.
Proof.
  intros [Prior (p & [Here Others] & Room & Kind & History)] Valid Initial.
  pose proof (proj1 (kept m t 0 0 Prior)) as Grew. split.
  - intros q Current. destruct (Others q Current) as [New|Old].
    + subst q. lia.
    + pose proof (Valid q Old). lia.
  - intros q [Current Selected]. destruct (Others q Current) as [New|Old].
    + subst q. exact History.
    + pose proof (proj2 (read_kept m t q (W 5) Prior (Valid q Old)) Selected) as Was.
      exact (AguaLPendingRuleRecursor.Kept input pins m q t (Initial q (conj Old Was)) Prior).
Qed.
Theorem insertion fuel v cv a b src n m vs t :
  PoolSmall m -> Sources m (span m) src n ->
  run P fuel "cons_block_recs_push" [v;cv;a;b;src;n] m = Ok (vs,t) ->
  Pushed m t.
Proof.
  intros Small Inputs Run. split.
  { exact (block fuel "cons_block_recs_push" [v;cv;a;b;src;n] m vs t eq_refl Small Run). }
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBlockPush.cons_block_recs_push_code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0347 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "rules_to_erec" [src;n] m) as [[values table]|err] eqn:Rules;
    reduce_body Body;[|discriminate].
  destruct (AguaLPendingRuleCopies.rules input pins k src n m values table Small Inputs Rules)
    as (d & Reply & First & Size & Rows).
  subst values. reduce_body Body.
  pose proof (proj1 (block k "rules_to_erec" [src;n] m [d;n] table eq_refl Small Rules)) as Small1.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "rec_info_rec" [cv;a;b;d;n] table) as [[info written]|err] eqn:Header;
    reduce_body Body;[|discriminate].
  destruct (AguaLPendingRuleCopies.seed input pins k cv a b d n table info written
    (span m) Small1 (proj1 First) Size Rows Header) as (p & Ptr & Second & Room & Tag & Origin).
  subst info. reduce_body Body.
  pose proof (proj1 (block k "rec_info_rec" [cv;a;b;d;n] table [p] written eq_refl Small1 Header))
    as Small2.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run P k "env_push" [v;p] written) as [[ret after]|err] eqn:Push;
    reduce_body Body;[|discriminate].
  injection Body as Signal Done. subst last.
  pose proof (f_equal heap Final) as End. cbn [heap setLoc] in End. subst t.
  pose proof (block k "env_push" [v;p] written ret after eq_refl Small2 Push) as Last.
  destruct (push _ _ _ _ _ _ Push) as [Here Others].
  exists p. split.
  - split;[exact Here|]. intros q Now. destruct (Others q Now) as [New|Old];[left;exact New|].
    right. apply (AguaLPendingRuleCopies.row_earlier _ _ _ _ First).
    exact (AguaLPendingRuleCopies.row_earlier _ _ _ _ Second Old).
  - split;[pose proof (proj1 (kept written after 0 0 Last));lia|]. split.
    + exact (proj1 (read_kept written after p (W 5) Last ltac:(lia)) Tag).
    + exact (AguaLPendingRuleRecursor.Kept input pins written p after Origin Last).
Qed.
Local Opaque abiFuelM.
Theorem reached owner k outputs args s v cv a b src n vs t :
  site abiFuelM (loaded input pins) owner (Datatypes.S k)
    (Call outputs "cons_block_recs_push" args) s ->
  evalArgs args s = Ok [v;cv;a;b;src;n] ->
  invoke P (exec P k) "cons_block_recs_push" [v;cv;a;b;src;n] s = Ok (vs,t) ->
  Sources (heap s) (span (heap s)) src n ->
  Pushed (heap s) (heap t) /\
  (Live (heap s) -> Published (heap s) -> Live (heap t) /\ Published (heap t)).
Proof.
  intros Site Args Run Inputs.
  pose proof (insertion k v cv a b src n (heap s) vs (heap t)
    (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ Site) Inputs
    (AguaLPendingTempListScratchIwParam.as_run _ _ _ _ _ _ Run)) as Added.
  split;[exact Added|exact (preserve _ _ Added)].
Qed.

Theorem empty_table owner k outputs args s v cv a b src vs t :
  site abiFuelM (loaded input pins) owner (Datatypes.S k)
    (Call outputs "cons_block_recs_push" args) s ->
  evalArgs args s = Ok [v;cv;a;b;src;W 0] ->
  invoke P (exec P k) "cons_block_recs_push" [v;cv;a;b;src;W 0] s = Ok (vs,t) ->
  Pushed (heap s) (heap t) /\
  (Live (heap s) -> Published (heap s) -> Live (heap t) /\ Published (heap t)).
Proof.
  intros Site Args Run. apply (reached owner k outputs args s v cv a b src (W 0) vs t Site Args Run).
  intros j p Index. rewrite zero_unsigned in Index. lia.
Qed.
End Loaded.
End AguaLPendingRuleBanks.
Print Assumptions ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.set_code
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.even
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.adjacent
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.apart
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.pairs
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.at_write
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.earlier
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.later
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.separate
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.overwrite
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.extra
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.post
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.index
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.install
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.push
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.read_kept
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.block
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.start
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.transport
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.preserve
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.insertion
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.reached
  ConLeche.AguaLPendingRuleBanks.AguaLPendingRuleBanks.empty_table.
