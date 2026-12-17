(** Header facts needed by the ordinary declaration publishers.
    The checked CI allocation exposes the stored kind. The temporary
    class record has no rules. The constructor record and the
    inductive record have different, non-recursor tags. *)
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
  AguaLPendingBlockRecord AguaLPendingRuleNested AguaLArenaWriteRecord
  AguaLBcePostContract AguaLBcePost AguaLErecCiReadback AguaLErecCiPool
  AguaCheckerErecCi AguaCheckerErecAlloc AguaCheckerDlpCopy
  AguaLEnvPromoteRecords AguaLPendingBlockStores AguaLPendingPinReadLevel
  AguaLInlineBody AguaLPendingTempListScratchIwParam AguaLPendingNameFields
  AguaCheckerSourcePart008 AguaCheckerSourcePart011 AguaCheckerSourcePart014
  AguaCheckerSourcePart023.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLPendingRuleHistoryWindow AguaLBcePostContract AguaLBcePost.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleHeaders.
Local Notation P := AguaCheckerSourceProgram.

Local Notation pool := AguaLEnvRecReadback.active.
Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.
Local Notation Row := AguaLPendingNameFields.Row.
Lemma class_code : lookup P "class_fe_r_rec" = Some AguaCheckerSourceFn0257.
Proof. reflexivity. Qed.
Lemma ctor_code : lookup P "ctor_info_rec" = Some AguaCheckerSourceFn0370.
Proof. reflexivity. Qed.
Lemma ind_code : lookup P "ind_info_rec" = Some AguaCheckerSourceFn0737.
Proof. reflexivity. Qed.
Lemma distinct :
  W 0 <> W 5 /\ W 1 <> W 5 /\ W 2 <> W 5 /\ W 3 <> W 5 /\ W 4 <> W 5.
Proof.
  destruct AguaLPendingRuleRecursor.tags as (A & B & C & D & E).
  repeat split;intro Same;
    first [rewrite Same,X64Words.eqb_refl in A|rewrite Same,X64Words.eqb_refl in B|
      rewrite Same,X64Words.eqb_refl in C|rewrite Same,X64Words.eqb_refl in D|
      rewrite Same,X64Words.eqb_refl in E];discriminate.
Qed.

Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb ld64 bound set64 exec invoke run.

Lemma ci k i kind s values t :
  PoolSmall (heap s) -> invoke P (exec P k) "erec_ci" [i;kind] s = Ok (values,t) ->
  exists p, values = [p] /\ span (heap t) = U p + 8 /\
    readWord (heap t) (tier0 136) p = kind.
Proof.
  intros Small Run.
  destruct (AguaLErecCiReadback.pool P k "erec_ci" "erec_alloc" "dlp_copy"
    i kind s values t Small checker_erec_ci_lookup checker_erec_alloc_lookup
    checker_dlp_copy_lookup Run)
    as (lo & n & base & p & _ & _ & _ & Reply & _ & _ & Fields & Top & _).
  destruct (AguaLErecCiPool.meaning P k "erec_ci" "erec_alloc" "dlp_copy"
    i kind s values t Small checker_erec_ci_lookup checker_erec_alloc_lookup
    checker_dlp_copy_lookup Run)
    as (lo' & n' & base' & q & copied & _ & _ & _ & Also & _ & _ & _ & Room & _).
  rewrite Reply in Also. injection Also as Eq. subst q.
  exists p. split;[exact Reply|]. split.
  - pose proof (proj2 (proj2 (@invoke_sizes P (exec P k) "erec_ci" [i;kind]
      values s t (fsound_exec P k) Run))) as Size.
    unfold span,AguaLEnvRecReadback.active. rewrite firstn_length,Top,Size.
    pose proof (U_range p). lia.
  - pose proof (f_equal (hd (W 0)) Fields) as First.
    change (readWord (heap t) (tier0 136) (add p (W 0)) = kind) in First.
    now rewrite add_zero in First.
Qed.

(** Keep the continuations abstract while taking each store. Values
    read by interior fields do not affect the published tag or count. *)
Lemma write_field k x y rest s r t :
  step P (exec P k) (Seq (St64 136 x y) rest) s = Ok (r,t) ->
  exists i v, evalE x s = Ok i /\ evalE y s = Ok v /\
    bound i (words (heap s) (tier0 136)) = true /\
    step P (exec P k) rest (State (set64 (heap s) (tier0 136) i v) (locals s)) = Ok (r,t).
Proof.
  intro Run. cbn [step] in Run.
  destruct (evalE x s) as [i|err] eqn:X;cbn [bind] in Run;[|discriminate Run].
  destruct (evalE y s) as [v|err] eqn:Y;cbn [bind] in Run;[|discriminate Run].
  destruct (bound i (words (heap s) (tier0 136))) eqn:B;cbn [bind] in Run;[|discriminate Run].
  exists i,v. split;[first [exact X|reflexivity]|]. split;[first [exact Y|reflexivity]|].
  split;[first [exact B|reflexivity]|exact Run].
Qed.
Lemma finish k test why x s r t :
  step P (exec P k) (Seq (Ite test (Stop why) Skip) (Return [Var x])) s = Ok (r,t) ->
  t = s /\ retVal r = [locals s x].
Proof.
  intro Run. cbn [step] in Run.
  destruct (evalC test s) as [[|]|err];cbn [bind step] in Run;[| |discriminate].
  - destruct (evalE why s);discriminate.
  - cbn [evalArgs evalE bind] in Run.
    injection Run as Signal Done. subst r t. split;reflexivity.
Qed.
Local Ltac store_next Body :=
  let i := fresh "i" in let v := fresh "v" in
  let X := fresh "Address" in let Y := fresh "Value" in
  let Slot := fresh "Slot" in let More := fresh "More" in
  let Addr := fresh "Addr" in let Val := fresh "Val" in
  destruct (write_field _ _ _ _ _ _ _ Body) as (i & v & X & Y & Slot & More);
  clear Body;
  cbn [evalE evalBin bind setLocs setLoc locals Nat.eqb hd tl] in X,Y;
  injection X as Addr;subst i;
  first [injection Y as Val;subst v|clear Y];
  cbn [heap setLocs setLoc locals] in Slot,More;rename More into Body.
Local Ltac finish_header Body Values Final :=
  let Done := fresh "Done" in let Reply := fresh "Reply" in let End := fresh "End" in
  destruct (finish _ _ _ _ _ _ _ Body) as [Done Reply];
  rewrite Done in Final; rewrite Reply in Values;
  cbn [locals setLocs setLoc Nat.eqb] in Values;
  pose proof (f_equal heap Final) as End;cbn [heap] in End;
  rewrite End,Values;cbn [hd].

Lemma temporary fuel args m values t :
  PoolSmall m -> run P fuel "class_fe_r_rec" args m = Ok (values,t) ->
  U (hd (W 0) values) + 9 <= span t /\ cell t (hd (W 0) values) 8 = W 0.
Proof.
  intros Small Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ class_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Values & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn0257] in Body.
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Body) as (temp & One & More).
  clear Body.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ One)
    as (sizes & bases & u & Read & Alloc & Last).
  cbn [evalArgs evalE bind] in Read. injection Read as Actual. subst sizes temp.
  pose proof (proj2 (AguaLPendingRuleRecursor.reservation _ _ _ _ _ Small
    (as_run _ _ _ _ _ _ Alloc))) as High.
  cbn [heap] in High. pose proof (limit (heap u)) as Capacity. rename More into Body.
  rewrite AguaLEnvPromoteRecords.u9 in High.
  do 9 (store_next Body). finish_header Body Values Final. split.
  - rewrite !AguaLPendingRuleNested.unchanged. lia.
  - unfold cell. apply read_word_here. assumption.
Qed.

Lemma ctor fuel args m values t :
  PoolSmall m -> run P fuel "ctor_info_rec" args m = Ok (values,t) ->
  U (hd (W 0) values) < span t /\
    readWord t (tier0 136) (hd (W 0) values) = W 4.
Proof.
  intros Small Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ ctor_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Values & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn0370] in Body.
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Body) as (temp & One & More).
  clear Body.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ One)
    as (sizes & bases & u & Read & Alloc & Last).
  cbn [evalArgs evalE bind] in Read. injection Read as Actual. subst sizes temp.
  pose proof (proj2 (AguaLPendingRuleRecursor.reservation _ _ _ _ _ Small
    (as_run _ _ _ _ _ _ Alloc))) as High.
  cbn [heap] in High. pose proof (limit (heap u)) as Capacity. rename More into Body.
  rewrite AguaLEnvPromoteRecords.u7 in High.
  do 7 (store_next Body). finish_header Body Values Final. split.
  - rewrite !AguaLPendingRuleNested.unchanged. lia.
  - repeat (rewrite read_word_set64_index by (apply AguaLPendingBlockRecord.distinct;lia)).
    apply read_word_here. assumption.
Qed.


(** Every er_put5 preserves the tag of any earlier record and the
    length of the active pool, and supplies its own first word. *)
Lemma put fuel p tag args s values t :
  U p + 5 < wordModulus ->
  invoke P (exec P fuel) "er_put5" (p::tag::args) s = Ok (values,t) ->
  span (heap t) = span (heap s) /\
  readWord (heap t) (tier0 136) p = tag /\
  (forall q, U q < U p ->
    readWord (heap t) (tier0 136) q = readWord (heap s) (tier0 136) q).
Proof.
  intros Room Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBlockStores.put_code Run)
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn0463 body step evalArgs evalE evalBin bind
    locals localsInit nth heap setHeap] in Body.
  repeat match type of Body with
  | context [if bound ?address ?array then _ else _] =>
      let Slot := fresh "Slot" in destruct (bound address array) eqn:Slot;
      cbn [step evalArgs evalE evalBin bind locals localsInit nth heap setHeap] in Body;
      [|discriminate Body]
  end.
  injection Body as Signal Done. subst last.
  rewrite Final. cbn [heap setHeap]. split.
  - rewrite !AguaLPendingRuleNested.unchanged. reflexivity.
  - split.
    + repeat (rewrite read_word_set64_index by (apply AguaLPendingBlockRecord.distinct;lia)).
      apply read_word_here. assumption.
    + intros q Prior.
      do 4 (rewrite read_word_set64_index by
        (intro Eq;apply (f_equal U) in Eq;rewrite AguaLPendingBlockRecord.offset in Eq by lia;lia)).
      apply read_word_set64_index. intro Eq. subst q. lia.
Qed.

Lemma take_put k xs a b es next s r t :
  step P (exec P k) (Seq (Call xs "er_put5" (a::b::es)) next) s = Ok (r,t) ->
  exists d tag args replies u,
    evalE a s = Ok d /\ evalE b s = Ok tag /\
    invoke P (exec P k) "er_put5" (d::tag::args) s = Ok (replies,u) /\
    step P (exec P k) next (setLocs u xs replies) = Ok (r,t).
Proof.
  intro Run. destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Run)
    as (mid & First & Tail).
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ First)
    as (actual & replies & u & Read & Call & Last).
  subst mid. cbn [evalArgs] in Read.
  destruct (bind_ok Read) as [d [X More]].
  destruct (bind_ok More) as [remainder [Rest Whole]].
  destruct (bind_ok Rest) as [tag [Y Again]].
  destruct (bind_ok Again) as [args [_ Reply]].
  injection Reply as R. subst remainder. injection Whole as Wrote. subst actual.
  exists d,tag,args,replies,u. exact (conj X (conj Y (conj Call Tail))).
Qed.

Lemma former fuel args m values t :
  PoolSmall m -> run P fuel "ind_info_rec" args m = Ok (values,t) ->
  U (hd (W 0) values) < span t /\
    readWord t (tier0 136) (hd (W 0) values) = W 3.
Proof.
  intros Small Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ ind_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Values & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn0737] in Body.
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Body) as (temp & One & More).
  clear Body.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ One)
    as (sizes & bases & u & Read & Alloc & Last).
  cbn [evalArgs evalE bind] in Read. injection Read as Actual. subst sizes temp.
  pose proof (proj2 (AguaLPendingRuleRecursor.reservation _ _ _ _ _ Small
    (as_run _ _ _ _ _ _ Alloc))) as High.
  cbn [heap] in High. pose proof (limit (heap u)) as Capacity. rename More into Body.
  rewrite AguaLEnvPromoteRecords.u20 in High.
  destruct (take_put _ _ _ _ _ _ _ _ _ Body) as (d & tag & tail & rs & a & X & Y & Put0 & Next).
  clear Body. cbn [evalE setLocs setLoc locals Nat.eqb bind] in X,Y.
  injection X as Dx. injection Y as Dy. subst d tag.
  destruct (put k (hd (W 0) bases) (W 3) tail (setLocs u [2%nat] bases) rs a ltac:(lia) Put0) as (Span0 & FirstWord & _).

  cbn [heap setLocs setLoc] in Span0.
  destruct (take_put _ _ _ _ _ _ _ _ _ Next)
    as (d5 & x5 & more5 & rs5 & b & X5 & _ & Put5 & Next5).
  clear Next. cbn [evalE evalBin setLocs setLoc locals Nat.eqb bind] in X5.
  rewrite (@invoke_locals _ _ _ _ _ _ _ Put0) in X5.
  cbn [setLocs setLoc locals Nat.eqb] in X5. injection X5 as Dx5. subst d5.
  pose proof (AguaLPendingBlockRecord.offset (hd (W 0) bases) 5 ltac:(lia) ltac:(lia)) as A5.
  destruct (put k (add (hd (W 0) bases) (W 5)) x5 more5 (setLocs a [3%nat] rs) rs5 b
    ltac:(lia) Put5) as (Span5 & _ & Earlier5).
  cbn [heap setLocs setLoc] in Span5,Earlier5.
  destruct (take_put _ _ _ _ _ _ _ _ _ Next5)
    as (d10 & x10 & more10 & rs10 & c & X10 & _ & Put10 & Next10).
  clear Next5. cbn [evalE evalBin setLocs setLoc locals Nat.eqb bind] in X10.
  rewrite (@invoke_locals _ _ _ _ _ _ _ Put5) in X10.
  cbn [setLocs setLoc locals Nat.eqb] in X10.
  rewrite (@invoke_locals _ _ _ _ _ _ _ Put0) in X10.
  cbn [setLocs setLoc locals Nat.eqb] in X10. injection X10 as Dx10. subst d10.
  pose proof (AguaLPendingBlockRecord.offset (hd (W 0) bases) 10 ltac:(lia) ltac:(lia)) as A10.
  destruct (put k (add (hd (W 0) bases) (W 10)) x10 more10 (setLocs b [3%nat] rs5) rs10 c
    ltac:(lia) Put10) as (Span10 & _ & Earlier10).
  cbn [heap setLocs setLoc] in Span10,Earlier10.
  destruct (take_put _ _ _ _ _ _ _ _ _ Next10)
    as (d15 & x15 & more15 & rs15 & e & X15 & _ & Put15 & End).
  clear Next10. cbn [evalE evalBin setLocs setLoc locals Nat.eqb bind] in X15.
  rewrite (@invoke_locals _ _ _ _ _ _ _ Put10) in X15.
  cbn [setLocs setLoc locals Nat.eqb] in X15.
  rewrite (@invoke_locals _ _ _ _ _ _ _ Put5) in X15.
  cbn [setLocs setLoc locals Nat.eqb] in X15.
  rewrite (@invoke_locals _ _ _ _ _ _ _ Put0) in X15.
  cbn [setLocs setLoc locals Nat.eqb] in X15. injection X15 as Dx15. subst d15.
  pose proof (AguaLPendingBlockRecord.offset (hd (W 0) bases) 15 ltac:(lia) ltac:(lia)) as A15.
  destruct (put k (add (hd (W 0) bases) (W 15)) x15 more15 (setLocs c [3%nat] rs10) rs15 e
    ltac:(lia) Put15) as (Span15 & _ & Earlier15).
  cbn [heap setLocs setLoc] in Span15,Earlier15.
  cbn [step evalArgs evalE bind setLocs setLoc locals Nat.eqb] in End.
  injection End as Signal Done. subst sig last.
  pose proof (f_equal heap Final) as Memory. cbn [heap setLocs setLoc] in Memory. subst t.
  cbn [retVal] in Values.
  rewrite (@invoke_locals _ _ _ _ _ _ _ Put15) in Values.
  cbn [setLocs setLoc locals Nat.eqb] in Values.
  rewrite (@invoke_locals _ _ _ _ _ _ _ Put10) in Values.
  cbn [setLocs setLoc locals Nat.eqb] in Values.
  rewrite (@invoke_locals _ _ _ _ _ _ _ Put5) in Values.
  cbn [setLocs setLoc locals Nat.eqb] in Values.
  rewrite (@invoke_locals _ _ _ _ _ _ _ Put0) in Values.
  cbn [setLocs setLoc locals Nat.eqb] in Values.
  rewrite Values. cbn [hd]. split;[lia|].
  rewrite Earlier15 by lia. rewrite Earlier10 by lia. rewrite Earlier5 by lia. exact FirstWord.
Qed.


Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation Trace := (AguaLPendingRuleRecursor.Trace input pins).
Local Notation Published := (AguaLPendingRuleRecursor.Published input pins).
Local Notation Live := AguaLPendingRuleBanks.Live.

Definition Fits m p :=
  U p < span m /\ (ld64 m (tier0 136) p = Ok (W 5) -> Trace m p).

Lemma other m p tag :
  U p < span m -> readWord m (tier0 136) p = tag -> tag <> W 5 -> Fits m p.
Proof.
  intros Room Word Diff. split;[exact Room|].
  intro Tag. exfalso. apply Diff. rewrite <- Word. exact (front_id_ld64 _ _ _ _ Tag).
Qed.
Lemma later m t p : Keep (pool m) t -> Fits m p -> Fits t p.
Proof.
  intros Prior [Inside Ready]. split.
  - pose proof (proj1 (kept m t 0 0 Prior)). lia.
  - intro Tag. exact (AguaLPendingRuleRecursor.Kept input pins m p t
      (Ready (proj2 (AguaLPendingRuleBanks.read_kept m t p (W 5) Prior Inside) Tag)) Prior).
Qed.

Lemma ci_fits k i kind s values t :
  PoolSmall (heap s) -> kind <> W 5 ->
  invoke P (exec P k) "erec_ci" [i;kind] s = Ok (values,t) ->
  Fits (heap t) (hd (W 0) values).
Proof.
  intros Small Kind Run.
  destruct (ci _ _ _ _ _ _ Small Run) as (p & Reply & End & Tag).
  subst values. cbn [hd]. exact (other (heap t) p kind ltac:(lia) Tag Kind).
Qed.

Lemma temporary_fits k args s values t :
  PoolSmall (heap s) ->
  invoke P (exec P k) "class_fe_r_rec" args s = Ok (values,t) ->
  Fits (heap t) (hd (W 0) values).
Proof.
  intros Small Run.
  destruct (temporary _ _ _ _ _ Small (as_run _ _ _ _ _ _ Run)) as [Room Zero].
  split;[lia|]. intro Tag. exact (AguaLPendingRuleRecursor.empty input pins _ _ Room Zero).
Qed.
Lemma ctor_fits k args s values t :
  PoolSmall (heap s) ->
  invoke P (exec P k) "ctor_info_rec" args s = Ok (values,t) ->
  Fits (heap t) (hd (W 0) values).
Proof.
  intros Small Run.
  destruct (ctor _ _ _ _ _ Small (as_run _ _ _ _ _ _ Run)) as [Room Tag].
  exact (other _ _ _ Room Tag (proj2 (proj2 (proj2 (proj2 distinct))))).
Qed.
Lemma former_fits k args s values t :
  PoolSmall (heap s) ->
  invoke P (exec P k) "ind_info_rec" args s = Ok (values,t) ->
  Fits (heap t) (hd (W 0) values).
Proof.
  intros Small Run.
  destruct (former _ _ _ _ _ Small (as_run _ _ _ _ _ _ Run)) as [Room Tag].
  exact (other _ _ _ Room Tag (proj1 (proj2 (proj2 (proj2 distinct))))).
Qed.

Lemma rows m :
  (Live m /\ Published m) <-> forall p, Row m p -> Fits m p.
Proof.
  split.
  - intros [Valid Known] p Here.
    exact (conj (Valid p Here) (fun Tag => Known p (conj Here Tag))).
  - intro Ready. split.
    + intros p Here. exact (proj1 (Ready p Here)).
    + intros p [Here Tag]. exact (proj2 (Ready p Here) Tag).
Qed.
Theorem push k v p s vs t :
  PoolSmall (heap s) -> Fits (heap s) p ->
  invoke P (exec P k) "env_push" [v;p] s = Ok (vs,t) ->
  Live (heap s) -> Published (heap s) -> Live (heap t) /\ Published (heap t).
Proof.
  intros Small Good Run Valid Known.
  pose proof (as_run _ _ _ _ _ _ Run) as Call.
  pose proof (AguaLPendingRuleBanks.block k "env_push" [v;p] _ _ _ eq_refl Small Call) as Keep0.
  destruct (AguaLPendingRuleBanks.push _ _ _ _ _ _ Call) as [_ Old].
  apply (proj2 (rows (heap t))). intros q Found. apply (later _ _ _ Keep0).
  destruct (Old q Found) as [New|Earlier].
  - now subst q.
  - exact (proj1 (rows (heap s)) (conj Valid Known) q Earlier).
Qed.
End Loaded.
End AguaLPendingRuleHeaders.
Print Assumptions ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.class_code
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.ctor_code
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.ind_code
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.distinct
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.ci
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.write_field
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.finish
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.temporary
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.ctor
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.put
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.take_put
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.former
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.other
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.later
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.ci_fits
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.temporary_fits
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.ctor_fits
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.former_fits
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.rows
  ConLeche.AguaLPendingRuleHeaders.AguaLPendingRuleHeaders.push.
