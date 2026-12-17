(** The string and list helpers publish either pin 53 or the first
    return value of str_param_sort. The latter is the parameter handle
    obtained before the calls to intern_succ and intern_sort. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLProtectedArray AguaLPendingNameFrame
  AguaLPendingLqPath AguaLPendingPersistentCode AguaLPendingWorkerGraphCode
  AguaLPendingPinReadLevel AguaLPendingLevelMemo AguaLPendingWorkerLevelSites
  AguaLPendingTempHandles AguaLPendingTempParamBounds AguaLPendingTempParamPath
  AguaLEnvPromoteCv AguaCheckerSourceProgram AguaCheckerSourcePart048.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLProtectedArray AguaLPendingLqPath
  AguaLPendingLevelMemo AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListStrings.
Local Notation P := AguaCheckerSourceProgram.
Local Notation active := AguaLPendingPersistentCode.active.
Local Notation Store := AguaLPendingTempParamBounds.Store.

Lemma closed : ArrayClosed 128 active P.
Proof. apply array_program_closed. vm_compute. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U exec run invoke ld64.
Lemma after k f vs m replies t : active f = true ->
  run P k f vs m = Ok (replies,t) -> pinned t = pinned m.
Proof.
  intros Active Run. pose proof (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run) as Call.
  pose proof (call_array_preserved _ _ _ _ _ _ _ _ _ closed Active Call (tier0 128) eq_refl) as Same.
  change (words t (tier0 128) = words m (tier0 128)) in Same.
  unfold pinned,readWord. now rewrite Same.
Qed.
Lemma parameter k args s vs t :
  Store (heap s) -> invoke P (exec P k) "str_param_sort" args s = Ok (vs,t) ->
  Low (hd (W 0) vs).
Proof.
  intros Param Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingWorkerLevelSites.str_code Run)
    as (r & u & Body & Reply & _). subst vs.
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1550] in Body.
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Body) as (a & First & More).
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ First) as (xs & vs & mid & Args & Call & Last).
  change (Ok [localsInit args 0] = Ok xs) in Args. injection Args as Eq. subst xs.
  pose proof (AguaLPendingTempParamBounds.low k (State (heap s) (localsInit args))
    (localsInit args 0) vs mid Param Call) as Narrow.
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ More) as (b & Second & End).
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ End) as (c & Third & Return).
  cbn [step evalArgs evalE bind] in Return. injection Return as Flag Final. subst r.
  change (Low (locals c 1)).
  assert (Back : locals c 1 = locals b 1).
  { destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Third) as (ys & ws & v & _ & Invoke & Eq).
    rewrite Eq. change (locals v 1 = locals b 1). now rewrite (@invoke_locals _ _ _ _ _ _ _ Invoke). }
  assert (Earlier : locals b 1 = locals a 1).
  { destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Second) as (ys & ws & v & _ & Invoke & Eq).
    rewrite Eq. change (locals v 1 = locals a 1). now rewrite (@invoke_locals _ _ _ _ _ _ _ Invoke). }
  rewrite Back,Earlier,Last.
  exact Narrow.
Qed.

Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Root : AguaLPendingWorkerGraphCode.ordinary root = true.
Hypothesis Param : Store initial.
Hypothesis Zero : Low (pinned initial).

Lemma from_param owner k args s t :
  site owner (Datatypes.S k) (Call [5%nat;6%nat] "str_param_sort" args) s ->
  step P (exec P k) (Call [5%nat;6%nat] "str_param_sort" args) s = Ok (Normal,t) ->
  Low (locals t 5).
Proof.
  intros Path Run.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run) as (xs & vs & mid & _ & Call & Last).
  subst t. destruct (AguaLPendingTempParamPath.path _ _ _ _ _ _ _ _ Root Param Path)
    as [[_ Quiet]|[_ Before]].
  - discriminate Quiet.
  - exact (parameter _ _ _ _ _ Before Call).
Qed.
Lemma from_pin owner k x s t :
  site owner (Datatypes.S k) (Call [x] "pin_word" [Const (W 53)]) s ->
  step P (exec P k) (Call [x] "pin_word" [Const (W 53)]) s = Ok (Normal,t) ->
  Low (locals t x).
Proof.
  intros Path Run.
  assert (Active : active root = true).
  { pose proof Root as Both. unfold AguaLPendingWorkerGraphCode.ordinary in Both.
    apply andb_true_iff in Both. exact (proj1 Both). }
  pose proof (proj2 (AguaLPendingNameFrame.prefix (arraySafeb 128 active)
    (fun t => words t (tier0 128)) closed (fun _ _ => eq_refl)
    (fun _ _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ => eq_refl)
    (fun j c v w Safe Step => step_array_preserved _ _ _ _ closed
      (exec_array_preserved _ _ _ j closed) c v Normal w Safe Step (tier0 128) eq_refl)
    _ _ _ _ _ _ _ _ Active Path)) as Keep.
  cbn [step evalArgs evalE bind] in Run. rewrite invoke_from_run in Run.
  destruct (run P k "pin_word" [W 53] (heap s)) as [[values endHeap]|err] eqn:Call;[|discriminate].
  cbn [bind] in Run. injection Run as End. subst t.
  destruct (AguaLPendingLevelMemo.pin _ _ _ _ Call) as [_ [Reply _]]. subst values.
  cbn [setLocs setLoc locals hd]. rewrite Nat.eqb_refl.
  change (Low (pinned (heap s))). unfold pinned,readWord. rewrite Keep. exact Zero.
Qed.
End Root.
End AguaLPendingTempListStrings.
Print Assumptions AguaLPendingTempListStrings.from_param.
Print Assumptions AguaLPendingTempListStrings.from_pin.
