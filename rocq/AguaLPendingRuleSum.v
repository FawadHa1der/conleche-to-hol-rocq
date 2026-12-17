(** The sum-rule generator reserves the smaller input length in IW.
    Each successful iteration initializes all eleven descriptor words in
    EREC, with zero mode, then writes the descriptor pointer. The suffix
    preserves both the earlier pointers and the descriptors they name. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLErecStoredFields
  AguaLPendingRuleStartFill AguaLPendingRuleHistories AguaLPendingRuleRecursor
  AguaLPendingRuleCopies AguaLPendingRuleBanks AguaLPendingBasisWidth
  AguaLPendingBlockRecord AguaLPendingRuleNested AguaLPendingIwPrefix
  AguaLProtectedArray AguaCheckerSourcePart050.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLPendingRuleHistoryWindow AguaLProtectedArray.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleSum.
Local Notation P := AguaCheckerSourceProgram.

Local Notation iw := AguaLPendingBlockRecord.cell.
Local Notation block := AguaLPendingRuleBanks.block.
Lemma go_code : lookup P "sum_rules_go" = Some AguaCheckerSourceFn1603.
Proof. reflexivity. Qed.
Lemma code : lookup P "sum_rules" = Some AguaCheckerSourceFn1602.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb ld64 bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Lemma quiet k f args m vs t :
  AguaLPendingIwPrefix.quiet f = true ->
  run P k f args m = Ok (vs,t) -> forall q, iw t q = iw m q.
Proof.
  intros Safe Run q.
  pose proof (call_array_preserved 200 _ _ _ _ _ _ _ _
    (array_program_closed _ _ _ (proj1 AguaLPendingIwPrefix.untouched))
    Safe (from_run _ _ _ _ _ _ Run) (tier0 200) eq_refl) as Keep.
  cbn [heap] in Keep. unfold iw,readWord. now rewrite Keep.
Qed.
Lemma minimum x y :
  U (if U y <? U x then y else x) = Z.min (U x) (U y).
Proof.
  destruct (U y <? U x) eqn:Test;[apply Z.ltb_lt in Test|apply Z.ltb_ge in Test];lia.
Qed.
Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation Pointed := (AguaLPendingRuleNested.Pointed input pins).
Local Notation Sources := (AguaLPendingRuleCopies.Sources input pins).
Definition Output m t dst len :=
  (forall q, U q < U dst -> iw t q = iw m q) /\
  forall j, 0 <= j < len -> Pointed t (iw t (add dst (W j))).
Lemma empty m dst len : len = 0 -> Output m m dst len.
Proof. intro Zero. split;[intros;reflexivity|intros j Inside;lia]. Qed.

(** First prove the induction step with the memory following the
    current stores left abstract. The next proof supplies that memory
    and all field and prefix facts from the successful execution. *)
Lemma extend m written t dst p len :
  0 < len -> U dst + len < wordModulus ->
  (forall q, U q < U dst -> iw written q = iw m q) ->
  iw written dst = p -> Pointed written p ->
  Keep (AguaLEnvRecReadback.active written) t ->
  Output written t (add dst (W 1)) (len-1) -> Output m t dst len.
Proof.
  intros More Safe Prior First Here Preserved [Keep0 Later].
  assert (Inc : U (add dst (W 1)) = U dst + 1) by
    (apply AguaLPendingBlockRecord.offset;lia).
  split.
  - intros q Small. rewrite (Keep0 q ltac:(lia)). exact (Prior _ Small).
  - intros j Inside. destruct (Z.eq_dec j 0) as [->|Pos].
    + rewrite add_zero,(Keep0 dst ltac:(lia)),First.
      exact (AguaLPendingRuleNested.preserve input pins _ _ _ Preserved Here).
    + pose proof (Later (j-1) ltac:(lia)) as Pick.
      rewrite add_assoc,add_word_constants in Pick. replace (1 + (j-1)) with j in Pick by lia.
      exact Pick.
Qed.

Lemma store200 m dst p :
  span (set64 m (tier0 200) dst p) = span m.
Proof.
  unfold span,AguaLEnvRecReadback.active. rewrite !firstn_length.
  rewrite read_word_set64_other by discriminate. now rewrite size_set64.
Qed.
Lemma go fuel root pref x nx y ny dst m vs t :
  PoolSmall m ->
  U dst + Z.min (U nx) (U ny) < wordModulus ->
  run P fuel "sum_rules_go" [root;pref;x;nx;y;ny;dst] m = Ok (vs,t) ->
  Output m t dst (Z.min (U nx) (U ny)).
Proof.
  revert x nx y ny dst m vs t. induction fuel as [|k IH];
    intros x nx y ny dst m vs t Small Room Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ go_code (from_run _ _ _ _ _ _ Run))
      as (sig & last & Body & Values & Final); [rewrite exec_zero in Body;discriminate|].
  assert (TakeBranch : forall test rest s r u,
    step P (exec P k) (Seq (Ite test (Return [Const (W 0)]) Skip) rest) s = Ok (r,u) ->
    (evalC test s = Ok true /\ u = s) \/
    (evalC test s = Ok false /\ step P (exec P k) rest s = Ok (r,u))).
  { intros test rest s r u H. cbn [step] in H.
    destruct (evalC test s) as [[|]|err] eqn:E; cbn [step evalArgs evalE bind] in H;
      [| |discriminate H].
    - injection H as Flag StateEq. left. split;[first [exact E|reflexivity]|now subst u].
    - right. split;[first [exact E|reflexivity]|exact H]. }
  assert (TakeAssign : forall slot expr rest s r u,
    step P (exec P k) (Seq (Assign slot expr) rest) s = Ok (r,u) ->
    exists v, step P (exec P k) rest (setLoc s slot v) = Ok (r,u)).
  { intros slot expr rest s r u H. cbn [step] in H.
    destruct (evalE expr s) as [v|err];cbn [bind] in H;[exists v;exact H|discriminate H]. }
  assert (TakeCall : forall outputs f es rest s r u,
    step P (exec P k) (Seq (Call outputs f es) rest) s = Ok (r,u) ->
    exists actual replies result,
      evalArgs es s = Ok actual /\
      run P k f actual (heap s) = Ok (replies,result) /\
      step P (exec P k) rest (setLocs (State result (locals s)) outputs replies) = Ok (r,u)).
  { intros outputs f es rest s r u H. cbn [step] in H.
    destruct (evalArgs es s) as [actual|err] eqn:A;cbn [bind] in H;[|discriminate H].
    rewrite invoke_from_run in H.
    destruct (run P k f actual (heap s)) as [[replies result]|err] eqn:C;
      cbn [bind] in H;[|discriminate H].
    exists actual,replies,result. split; [first [exact A|reflexivity]|].
    split; [first [exact C|reflexivity]|exact H]. }
  assert (TakeStore : forall a x0 y0 rest s r u,
    step P (exec P k) (Seq (St64 a x0 y0) rest) s = Ok (r,u) ->
    exists i v, evalE x0 s = Ok i /\ evalE y0 s = Ok v /\
      bound i (words (heap s) (tier0 a)) = true /\
      step P (exec P k) rest
        (State (set64 (heap s) (tier0 a) i v) (locals s)) = Ok (r,u)).
  { intros a x0 y0 rest s r u H. cbn [step] in H.
    destruct (evalE x0 s) as [i|err] eqn:X;cbn [bind] in H;[|discriminate H].
    destruct (evalE y0 s) as [v|err] eqn:Y;cbn [bind] in H;[|discriminate H].
    destruct (bound i (words (heap s) (tier0 a))) eqn:B;cbn [bind] in H;[|discriminate H].
    exists i,v. split;[first [exact X|reflexivity]|]. split;[first [exact Y|reflexivity]|].
    split;[first [exact B|reflexivity]|exact H]. }
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1603 body] in Body.
  destruct (TakeBranch _ _ _ _ _ Body) as [[Halt Done]|[Guard Continue]].
  { subst last. apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    apply empty. pose proof (U_range nx). pose proof (U_range ny).
    reduce_body Halt. destruct (X64Words.eqb nx (W 0)) eqn:Left; cbn [bind] in Halt.
    - apply X64Words.eqb_spec in Left. subst nx. rewrite zero_unsigned. lia.
    - reduce_body Halt. injection Halt as Right. apply X64Words.eqb_spec in Right.
      subst ny. rewrite zero_unsigned. lia. }
  reduce_body Guard. destruct (X64Words.eqb nx (W 0)) eqn:Left;cbn [bind] in Guard;
    [discriminate Guard|].
  reduce_body Guard. injection Guard as Right.
  clear Body. rename Continue into Body.
  pose proof (AguaLPendingBasisWidth.pred nx Left) as DecX.
  pose proof (AguaLPendingBasisWidth.pred ny Right) as DecY.
  pose proof (U_range (sub nx (W 1))) as RX. pose proof (U_range (sub ny (W 1))) as RY.
  assert (Dec : Z.min (U (sub nx (W 1))) (U (sub ny (W 1))) =
    Z.min (U nx) (U ny) - 1) by lia.
  assert (Inc : U (add dst (W 1)) = U dst + 1)
    by (apply AguaLPendingBlockRecord.offset;lia).
  do 5 (let v := fresh "value" in let More := fresh "More" in
    destruct (TakeAssign _ _ _ _ _ _ Body) as [v More];
    clear Body;rename More into Body).
  destruct (TakeCall _ _ _ _ _ _ _ Body) as (params & bits & mid & _ & Bits & More).
  clear Body. cbn [heap setLoc] in Bits.
  destruct (TakeCall _ _ _ _ _ _ _ More) as (args & bases & reserved & Read & Alloc & Stores).
  clear More. cbn [evalArgs evalE bind] in Read. injection Read as Args. subst args.
  cbn [heap setLocs setLoc] in Alloc.
  rename Stores into Body.
  do 12 (
    let i := fresh "i" in let v := fresh "v" in
    let X := fresh "Address" in let Y := fresh "Value" in
    let Slot := fresh "Slot" in let More := fresh "More" in
    let Addr := fresh "Addr" in let Val := fresh "Val" in
    destruct (TakeStore _ _ _ _ _ _ _ Body) as (i & v & X & Y & Slot & More);
    clear Body;
    cbn [evalE evalBin bind setLocs setLoc locals localsInit nth Nat.eqb hd tl] in X,Y;
    injection X as Addr;injection Y as Val;subst i v;
    cbn [heap setLocs setLoc locals] in Slot,More;rename More into Body).
  destruct (TakeCall _ _ _ _ _ _ _ Body) as (nextArgs & replies & after & Eval & Tail & End).
  clear Body.
  cbn [evalArgs evalE evalBin bind setLocs setLoc locals localsInit nth Nat.eqb hd tl] in Eval.
  injection Eval as Next. subst nextArgs.
  cbn [heap] in Tail.
  match type of Tail with
  | run _ _ "sum_rules_go" _ ?updated = _ => set (written := updated) in Tail
  end.
  cbn [step evalArgs evalE bind setLocs setLoc] in End.
  injection End as Signal Done. subst last.
  apply (f_equal heap) in Final. cbn [heap setLocs setLoc] in Final. subst t.
  pose proof (call_pool _ _ _ _ _ _ _ (from_run _ _ _ _ _ _ Bits) Small) as Small1.
  change (PoolSmall mid) in Small1.
  pose proof (proj2 (AguaLPendingRuleRecursor.reservation _ _ _ _ _ Small1 Alloc)) as High.
  rewrite AguaLPendingRuleNested.eleven in High. pose proof (limit reserved) as Capacity.
  assert (Small2 : PoolSmall written).
  { pose proof (call_pool _ _ _ _ _ _ _ (from_run _ _ _ _ _ _ Alloc) Small1) as Fits.
    change (PoolSmall reserved) in Fits.
    unfold written,PoolSmall. rewrite !size_set64. exact Fits. }
  pose proof (block k "sum_rules_go"
    [root;pref;add x (W 1);sub nx (W 1);add y (W 1);sub ny (W 1);add dst (W 1)]
    written replies after eq_refl Small2 Tail) as Kept.
  pose proof (IH (add x (W 1)) (sub nx (W 1)) (add y (W 1)) (sub ny (W 1))
    (add dst (W 1)) written replies after Small2 ltac:(lia) Tail) as Later.
  rewrite Dec in Later.
  apply (extend m written after dst (hd (W 0) bases) (Z.min (U nx) (U ny)));
    [lia|exact Room| | | |exact Kept|exact Later].
  - intros q Old. unfold written,iw.
    rewrite read_word_set64_index by (intro Eq;subst q;lia).
    repeat (rewrite read_word_set64_other by discriminate).
    change (iw reserved q = iw m q).
    rewrite (quiet _ "erec_alloc" _ _ _ _ eq_refl Alloc q).
    exact (quiet _ "rec_rule_bits" _ _ _ _ eq_refl Bits q).
  - unfold written,iw. apply read_word_here. assumption.
  - split.
    + unfold written. rewrite store200,!AguaLPendingRuleNested.unchanged. lia.
    + intro Mode. exfalso. apply Mode. unfold written,cell.
      rewrite read_word_set64_other by discriminate.
      repeat (rewrite read_word_set64_index by (apply AguaLPendingBlockRecord.separate;lia)).
      apply read_word_here. assumption.
Qed.

Lemma produce k root pref x nx y ny n m bases reserved rs t :
  PoolSmall m -> U n = Z.min (U nx) (U ny) ->
  run P k "iw_alloc" [n] m = Ok (bases,reserved) ->
  run P k "sum_rules_go" [root;pref;x;nx;y;ny;hd (W 0) bases] reserved = Ok (rs,t) ->
  Sources t (span t) (hd (W 0) bases) n.
Proof.
  intros Small Count Alloc Run.
  destruct (AguaLPendingBlockRecord.alloc _ _ _ _ _ Alloc) as (Base & Room & _).
  pose proof (call_pool _ _ _ _ _ _ _ (from_run _ _ _ _ _ _ Alloc) Small) as Small1.
  change (PoolSmall reserved) in Small1.
  pose proof (proj2 (go k root pref x nx y ny (hd (W 0) bases) reserved rs t
    Small1 ltac:(lia) Run)) as Rows.
  intros j p Inside Read. pose proof (Rows j ltac:(lia)) as Row.
  pose proof (front_id_ld64 _ _ _ _ Read) as AtCell.
  change (iw t (add (hd (W 0) bases) (W j)) = p) in AtCell.
  rewrite AtCell in Row. exact Row.
Qed.
Theorem sum fuel root key pref x nx y ny m vs t :
  PoolSmall m ->
  run P fuel "sum_rules" [root;key;pref;x;nx;y;ny] m = Ok (vs,t) ->
  Sources t (span t) (hd (W 0) vs) (hd (W 0) (tl vs)).
Proof.
  intros Small Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Values & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1602 body] in Body. reduce_body Body.
  pose proof (minimum nx ny) as Count.
  revert Count. destruct (U ny <? U nx) eqn:Guard; intro Count.
  all: reduce_body Body; rewrite invoke_from_run in Body;cbn [heap setLoc] in Body.
  all: match type of Body with
  | context [run ?prog ?fuel "iw_alloc" ?args ?start] =>
      destruct (run prog fuel "iw_alloc" args start) as [[bases reserved]|err] eqn:Alloc;
        reduce_body Body;[|discriminate Body]
  end.
  all: rewrite invoke_from_run in Body;cbn [heap setLoc] in Body;
    destruct (run P k "sum_rules_go" [root;pref;x;nx;y;ny;hd (W 0) bases] reserved)
      as [[rs next]|err] eqn:Walk;reduce_body Body;[|discriminate].
  all: injection Body as Signal Done;subst sig last vs;cbn [retVal hd tl];
    apply (f_equal heap) in Final;cbn [heap setLoc] in Final;subst t;
    exact (produce k root pref x nx y ny _ m bases reserved rs next Small Count Alloc Walk).
Qed.
End Loaded.
End AguaLPendingRuleSum.
Print Assumptions ConLeche.AguaLPendingRuleSum.AguaLPendingRuleSum.go_code
  ConLeche.AguaLPendingRuleSum.AguaLPendingRuleSum.code
  ConLeche.AguaLPendingRuleSum.AguaLPendingRuleSum.quiet
  ConLeche.AguaLPendingRuleSum.AguaLPendingRuleSum.minimum
  ConLeche.AguaLPendingRuleSum.AguaLPendingRuleSum.empty
  ConLeche.AguaLPendingRuleSum.AguaLPendingRuleSum.extend
  ConLeche.AguaLPendingRuleSum.AguaLPendingRuleSum.store200
  ConLeche.AguaLPendingRuleSum.AguaLPendingRuleSum.go
  ConLeche.AguaLPendingRuleSum.AguaLPendingRuleSum.produce
  ConLeche.AguaLPendingRuleSum.AguaLPendingRuleSum.sum.
