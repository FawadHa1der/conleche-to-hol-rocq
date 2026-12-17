(** A reached promotion reads the changing source in EREC. During a
    successful traversal a write can alias a later source. Such a write
    introduces a narrow word, so the source condition survives either way. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaPoolReadback AguaLArenaPromotionList AguaLEnvPromoteSlice
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempHandles AguaLPendingBasisWidth AguaLPendingTempListPiResult
  AguaLPendingTempListPiPrefix AguaLFrontIdGet AguaCheckerSourcePart042
  AguaLPendingRuleStartFill.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaPromotionList AguaLArenaPoolReadback AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingRuleStartFill.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleStartPromote.
Local Notation P := AguaCheckerSourceProgram.

Local Notation Low := AguaLPendingTempHandles.Low.
Local Notation Direct := AguaLPendingTempListPiResult.Direct.
Local Notation row := (AguaLEnvPromoteSlice.Writes AguaLArenaPromotionList.Levels).
Local Opaque AguaCheckerSourceProgram W U exec invoke run ld64 bound set64 add sub X64Words.eqb.
Definition Source m src n := forall j, 0 <= j < U n ->
  Direct (readWord m (tier0 136) (add src (W j))).
Lemma narrow m src n : Filled m src n -> Source m src n.
Proof. intros Before j InRange _. exact (Before j InRange). Qed.
Lemma move m t src n :
  words t (tier0 136) = words m (tier0 136) -> Source m src n -> Source t src n.
Proof.
  intros Same Before j Index. unfold readWord. rewrite Same. exact (Before j Index).
Qed.
Lemma tail m src n d v :
  Source m src n -> X64Words.eqb n (W 0) = false -> Low v ->
  Source (set64 m (tier0 136) d v) (add src (W 1)) (sub n (W 1)).
Proof.
  intros Before More Small j Index.
  pose proof (AguaLPendingBasisWidth.pred _ More).
  rewrite add_assoc, add_word_constants, read_word_set64.
  match goal with
  | |- Direct (if ?b then _ else _) => destruct b; [intros _; exact Small|exact (Before (1+j) ltac:(lia))]
  end.
Qed.
Section Loaded.
Variables input pins : list X64Words.byte.
Variable fuel : nat.
Local Notation At := (site fuel (loaded input pins)).
Definition Started k depth src n base m :=
  At "promote_l_list" k (body AguaCheckerSourceFn1344)
    (State m (localsInit [depth;src;n;base])).
Lemma head k start c tail mid :
  At "promote_l_list" (Datatypes.S k) (Seq c tail) start ->
  step P (exec P k) c start = Ok (Normal,mid) ->
  At "promote_l_list" (Datatypes.S k) tail mid.
Proof. intros Path Run. exact (@Second _ _ _ _ _ _ _ _ _ _ Path Run). Qed.
Lemma assign k start i e tail v :
  At "promote_l_list" (Datatypes.S k) (Seq (Assign i e) tail) start ->
  evalE e start = Ok v ->
  At "promote_l_list" (Datatypes.S k) tail (setLoc start i v).
Proof. intros Path Read. eapply head;[exact Path|]. cbn [step]. rewrite Read. reflexivity. Qed.
Definition prefix m depth src n base h :=
  setLoc (State m (localsInit [depth;src;n;base])) 4 h.
Definition stepCall := Call [5%nat] "promote_l" [Var 0;Var 4].
Definition stepWrite := St64 136 (Var 3) (Var 5).
Definition stepTail := Call [6%nat] "promote_l_list"
  [Var 0;Binary BAdd (Var 1) (Const (W 1));Binary BSub (Var 2) (Const (W 1));
   Binary BAdd (Var 3) (Const (W 1))].
Definition suffix := Seq stepCall (Seq stepWrite (Seq stepTail (Return [Const (W 0)]))).
Lemma ready k depth src n base m h :
  Started (Datatypes.S k) depth src n base m ->
  X64Words.eqb n (W 0) = false ->
  ld64 m (tier0 136) src = Ok h ->
  At "promote_l_list" (Datatypes.S k) suffix (prefix m depth src n base h).
Proof.
  intros Path More Load. unfold Started in Path. cbn [body AguaCheckerSourceFn1344] in Path.
  assert (Passed : step P (exec P k)
    (Ite (Compare AguaL.Eq (Var 2) (Const (W 0))) (Return [Const (W 0)]) Skip)
    (State m (localsInit [depth;src;n;base])) = Ok (Normal,State m (localsInit [depth;src;n;base]))).
  { cbn [step evalC evalCmp evalE bind locals localsInit nth]. rewrite More. reflexivity. }
  pose proof (head _ _ _ _ _ Path Passed) as Before.
  exact (assign _ _ _ _ _ h Before Load).
Qed.
Definition updated depth src n base h ys u :=
  setLocs (State u (locals (prefix u depth src n base h))) [5%nat] ys.
Lemma onward k depth src n base m h ys u :
  At "promote_l_list" (Datatypes.S k) suffix (prefix m depth src n base h) ->
  run P k "promote_l" [depth;h] m = Ok (ys,u) ->
  bound base (words u (tier0 136)) = true ->
  Started k depth (add src (W 1)) (sub n (W 1)) (add base (W 1))
    (set64 u (tier0 136) base (hd (W 0) ys)).
Proof.
  intros Path Run Slot.
  assert (Call : step P (exec P k) stepCall (prefix m depth src n base h)
     = Ok (Normal,updated depth src n base h ys u)).
  { cbn [stepCall step evalArgs evalE bind].
    rewrite invoke_from_run.
    cbn [prefix heap locals setLoc localsInit nth Nat.eqb].
    rewrite Run. reflexivity. }
  pose proof (head _ _ _ _ _ Path Call) as ToStore.
  assert (Store : step P (exec P k) stepWrite (updated depth src n base h ys u) =
    Ok (Normal,setHeap (updated depth src n base h ys u) (set64 u (tier0 136) base (hd (W 0) ys)))).
  { cbn [stepWrite step evalE bind].
    cbn [updated prefix setLocs bind setLoc locals localsInit heap nth hd tl Nat.eqb].
    rewrite Slot. reflexivity. }
  pose proof (head _ _ _ _ _ ToStore Store) as Tail.
  exact (@Descend _ _ _ _ _ _ _ _ _ _ [depth;add src (W 1);sub n (W 1);add base (W 1)] _
    (@First _ _ _ _ _ _ _ _ _ Tail) eq_refl (AguaLEnvPromoteSlice.list_code AguaLArenaPromotionList.Levels)).
Qed.

Theorem writes depth k m src n d t ws :
  row depth k m src n d t ws ->
  Started k depth src n d m -> Source m src n ->
  Preserve m t /\ Filled t d n.
Proof.
  intro Writes. induction Writes as
    [k m src n d Empty|k m src n d x vs after t rest More Load Call Slot Later IH];
    intros Path Before.
  - exact (AguaLPendingRuleStartFill.empty _ _ _ Empty).
  - change (run P k "promote_l" [depth;x] m = Ok (vs,after)) in Call.
    pose proof (ready _ _ _ _ _ _ _ Path More Load) as Here.
    pose proof (onward _ _ _ _ _ _ _ _ _ Here Call Slot) as Next.
    assert (Input : Direct x).
    { rewrite <- (AguaLFrontIdGet.front_id_ld64 _ _ _ _ Load).
      pose proof (AguaLPendingBasisWidth.pred _ More).
      pose proof (U_range (sub n (W 1))).
      pose proof (Before 0 ltac:(lia)) as FirstCell. now rewrite add_zero in FirstCell. }
    assert (Small : Low (hd (W 0) vs)).
    { exact (AguaLPendingTempListPiResult.promoted input pins fuel
        (AguaLPendingTempListPiPrefix.tables input pins fuel) k
        "promote_l_list" [5%nat] [Var 0;Var 4] (prefix m depth src n d x) depth x vs after
        (@First _ _ _ _ _ _ _ _ _ Here) eq_refl Call Input). }
    destruct (AguaLEnvPromoteSlice.element AguaLArenaPromotionList.Levels k [depth;x] m vs after Call) as [Same _].
    destruct (IH Next (tail _ _ _ _ _ (move _ _ _ _ Same Before) More Small)) as [Keeps Fill].
    destruct (prepend after t d n _ More Slot Small Keeps Fill) as [Kept Done].
    exact (conj (chain _ _ _ (frame _ _ Same) Kept) Done).
Qed.
End Loaded.
End AguaLPendingRuleStartPromote.
