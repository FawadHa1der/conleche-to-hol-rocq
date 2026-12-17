(** Descend to the promote_l call of each actually completed
    iteration. The source load refers to that iteration's changed
    heap, even if a prior allocation touched the source array. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingTempHandles
  AguaLPendingPinReadLevel AguaLPendingExprRows AguaLPendingMissScope
  AguaLPendingTempListPiStore AguaLPendingTempListPiWrapper
  AguaLArenaMemory AguaLArenaPool AguaLArenaPromotionList AguaLFrontIdGet
  AguaCheckerSourceProgram AguaCheckerSourcePart040 AguaCheckerSourcePart041 AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingTempHandles
  AguaLPendingTempListPiStore AguaLArenaMemory AguaLArenaPool AguaLArenaPromotionList AguaLFrontIdGet.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLPendingSliceHandoff AguaLPendingPoolLists
  AguaLPendingTempListAfterPiLoop AguaLPendingTempListPiResult AguaLPendingTempListPiArm.
Import AguaLPendingSliceHandoff.
Module AguaLPendingTempListPiWalk.
Local Notation P := AguaCheckerSourceProgram.
Module D := AguaLPendingPinReadLevel.
Module E := AguaLPendingExprRows.
Module L := AguaLPendingTempListAfterPiLoop.
Module R := AguaLPendingTempListPiResult.
Module A := AguaLPendingTempListPiArm.
Local Opaque AguaCheckerSourceProgram W U exec invoke ld64 bound set64 add sub X64Words.eqb.
Section Loaded.
Variables input pins : list X64Words.byte.
Variable fuel : nat.
Local Notation At := (site fuel (loaded input pins)).
Hypothesis Tables : A.Tables fuel (loaded input pins).
Definition Inputs k depth src n base m :=
  forall j x before answers after,
    L.Iter k depth src n base m j x before answers after -> R.Direct x.
Definition Started k depth src n base m :=
  At "promote_l_pool" k (body AguaCheckerSourceFn1345)
    (State m (localsInit [depth;src;n;base])).
Lemma head k start c tail mid :
  At "promote_l_pool" (Datatypes.S k) (Seq c tail) start ->
  step P (exec P k) c start = Ok (Normal,mid) ->
  At "promote_l_pool" (Datatypes.S k) tail mid.
Proof. intros Path Run. exact (@Second _ _ _ _ _ _ _ _ _ _ Path Run). Qed.
Lemma assign k start i e tail v :
  At "promote_l_pool" (Datatypes.S k) (Seq (Assign i e) tail) start ->
  evalE e start = Ok v ->
  At "promote_l_pool" (Datatypes.S k) tail (setLoc start i v).
Proof. intros Path Read. eapply head;[exact Path|]. cbn [step]. rewrite Read. reflexivity. Qed.
Definition prefix m depth src n base h :=
  setLoc (setLoc (setLoc (State m (localsInit [depth;src;n;base])) 7 (poolTier base))
    8 (evalBin BShl (poolTier base) (W 40))) 4 h.
Definition stepCall := Call [5%nat] "promote_l" [Var 0;Var 4].
Definition stepWrite := St64T 0 (Var 7) (Binary BSub (Var 3) (Var 8)) (Var 5).
Definition stepTail := Call [6%nat] "promote_l_pool"
  [Var 0;Binary BAdd (Var 1) (Const (W 1));Binary BSub (Var 2) (Const (W 1));
   Binary BAdd (Var 3) (Const (W 1))].
Definition suffix := Seq stepCall (Seq stepWrite (Seq stepTail (Return [Const (W 0)]))).
Lemma ready k depth src n base m h :
  Started (Datatypes.S k) depth src n base m ->
  X64Words.eqb n (W 0) = false ->
  ld64 m (tierA 0 (poolTier src)) (poolIndex src) = Ok h ->
  At "promote_l_pool" (Datatypes.S k) suffix (prefix m depth src n base h).
Proof.
  intros Path More Load. unfold Started in Path. cbn [body AguaCheckerSourceFn1345] in Path.
  assert (Passed : step P (exec P k)
    (Ite (Compare AguaL.Eq (Var 2) (Const (W 0))) (Return [Const (W 0)]) Skip)
    (State m (localsInit [depth;src;n;base])) = Ok (Normal,State m (localsInit [depth;src;n;base]))).
  { cbn [step evalC evalCmp evalE bind locals localsInit nth]. rewrite More. reflexivity. }
  pose proof (head _ _ _ _ _ Path Passed) as Before.
  pose proof (assign _ _ _ _ _ (poolTier base) Before eq_refl) as Tier.
  pose proof (assign _ _ _ _ _ (evalBin BShl (poolTier base) (W 40)) Tier eq_refl) as Shift.
  exact (assign _ _ _ _ _ h Shift Load).
Qed.
Definition updated depth src n base h ys u :=
  setLocs (State u (locals (prefix u depth src n base h))) [5%nat] ys.
Lemma onward k depth src n base m h ys u :
  At "promote_l_pool" (Datatypes.S k) suffix (prefix m depth src n base h) ->
  run P k "promote_l" [depth;h] m = Ok (ys,u) ->
  poolTier base = W 1 ->
  bound (poolIndex base) (words u (tierA 0 (poolTier base))) = true ->
  Started k depth (add src (W 1)) (sub n (W 1)) (add base (W 1))
    (poolStore u base (hd (W 0) ys)).
Proof.
  intros Path Run Tier Slot.
  assert (Call : step P (exec P k) stepCall (prefix m depth src n base h)
     = Ok (Normal,updated depth src n base h ys u)).
  { cbn [stepCall step evalArgs evalE bind].
    rewrite invoke_from_run.
    cbn [prefix heap locals setLoc localsInit nth Nat.eqb].
    rewrite Run. reflexivity. }
  pose proof (head _ _ _ _ _ Path Call) as ToStore.
  assert (Store : step P (exec P k) stepWrite (updated depth src n base h ys u) =
    Ok (Normal,setHeap (updated depth src n base h ys u) (poolStore u base (hd (W 0) ys)))).
  { cbn [stepWrite step evalE bind].
    change ((if bound (sub base (evalBin BShl (poolTier base) (W 40))) (words u (tierA 0 (poolTier base)))
      then Ok (Normal, setHeap (updated depth src n base h ys u)
        (set64 u (tierA 0 (poolTier base)) (sub base (evalBin BShl (poolTier base) (W 40))) (hd (W 0) ys)))
      else Error OutOfBounds) =
      Ok (Normal,setHeap (updated depth src n base h ys u) (poolStore u base (hd (W 0) ys)))).
    rewrite (AguaLPendingPoolLists.offset _ Tier),Slot. reflexivity. }
  pose proof (head _ _ _ _ _ ToStore Store) as Tail.
  exact (@Descend _ _ _ _ _ _ _ _ _ _ [depth;add src (W 1);sub n (W 1);add base (W 1)] _
    (@First _ _ _ _ _ _ _ _ _ Tail) eq_refl L.code).
Qed.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.
Local Lemma plus x y : evalBin BAdd x y = add x y.
Proof. reflexivity. Qed.
Local Lemma minus x y : evalBin BSub x y = sub x y.
Proof. reflexivity. Qed.
Local Lemma shifted x : evalBin BShr x (W 40) = poolTier x.
Proof. reflexivity. Qed.
Local Lemma masked x : evalBin BAnd x (W 1099511627775) = poolIndex x.
Proof. reflexivity. Qed.
Local Opaque poolTier poolIndex.
Local Ltac expand H :=
  repeat rewrite plus in H; repeat rewrite minus in H;
  repeat rewrite shifted in H; repeat rewrite masked in H.
Lemma prepend k depth src n base m h ys u :
  ld64 m (tierA 0 (poolTier src)) (poolIndex src) = Ok h ->
  run P k "promote_l" [depth;h] m = Ok (ys,u) ->
  Low (hd (W 0) ys) ->
  L.Narrow k depth (add src (W 1)) (sub n (W 1)) (add base (W 1))
    (poolStore u base (hd (W 0) ys)) ->
  L.Narrow (Datatypes.S k) depth src n base m.
Proof.
  intros Read Run Small Rest j x a vs b Event.
  inversion Event as [k0 d0 src0 n0 base0 m0 h0 vs0 t0 More Load Level
    |k0 d0 src0 n0 base0 m0 h0 vs0 t0 j0 y0 a0 vals0 b0 More Load Level Later];subst.
  - congruence.
  - rewrite Read in Load. injection Load as Same. subst h0.
    rewrite Run in Level. injection Level as Result End. subst vs0 t0.
    exact (Rest _ _ _ _ _ Later).
Qed.
Theorem narrow k depth src n base m vs t :
  Started k depth src n base m ->
  poolTier base = W 1 -> U (poolIndex base) + U n < 1099511627776 ->
  run P k "promote_l_pool" [depth;src;n;base] m = Ok (vs,t) ->
  Inputs k depth src n base m -> L.Narrow k depth src n base m.
Proof.
  revert src n base m vs t. induction k as [|k IH]; intros src n base m vs t Path Tier Room Run Width;
    unfold run in Run; destruct (bind_ok Run) as [[ret endState] [Called _]];
    destruct (@invoke_body _ _ _ _ _ _ _ _ L.code Called)
      as (r & last & Body & _ & Last); [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1345] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Zero; reduce_body Body.
  - intros j x before answers after Event. inversion Event;congruence.
  - expand Body.
    destruct (ld64 m (tierA 0 (poolTier src)) (poolIndex src)) as [h|err] eqn:Load;
      reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. reduce_body Body.
    destruct (run P k "promote_l" [depth;h] m) as [[ys u]|err] eqn:Level;
      reduce_body Body; [|discriminate]. expand Body.
    rewrite (AguaLPendingPoolLists.offset _ Tier) in Body.
    destruct (bound (poolIndex base) (words u (tierA 0 (poolTier base)))) eqn:Slot;
      reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. reduce_body Body. expand Body.
    lazymatch type of Body with
    | context [run ?prog ?fuel ?name ?args ?start] =>
      destruct (run prog fuel name args start) as [[rs out]|err] eqn:More;
        reduce_body Body; [|discriminate]
    end.
    change (run P k "promote_l_pool"
       [depth;add src (W 1);sub n (W 1);add base (W 1)] (poolStore u base (hd (W 0) ys))
       = Ok (rs,out)) in More.
    pose proof (ready _ _ _ _ _ _ _ Path Zero Load) as Here.
    pose proof (onward _ _ _ _ _ _ _ _ _ Here Level Tier Slot) as Next.
    pose proof (Width _ _ _ _ _ (L.Current _ _ _ _ base _ _ _ _ Zero Load Level)) as Input.
    assert (Small : Low (hd (W 0) ys)).
    { exact (R.promoted input pins fuel Tables k "promote_l_pool" [5%nat] [Var 0;Var 4]
        (prefix m depth src n base h) depth h ys u
        (@First _ _ _ _ _ _ _ _ _ Here) eq_refl Level Input). }
    destruct (AguaLPendingPoolLists.advance _ _ Zero Room) as [Same Fits].
    assert (Sub : Inputs k depth (add src (W 1)) (sub n (W 1)) (add base (W 1))
        (poolStore u base (hd (W 0) ys))).
    { intros j x before answers after Event. apply (Width j x before answers after).
      exact (L.Subsequent _ _ _ _ _ _ _ _ _ _ _ _ _ _ Zero Load Level Event). }
    exact (prepend _ _ _ _ _ _ _ _ _ Load Level Small
      (IH _ _ _ _ _ _ Next (eq_trans Same Tier) Fits More Sub)).
Qed.
End Loaded.
End AguaLPendingTempListPiWalk.
Print Assumptions AguaLPendingTempListPiWalk.narrow.
