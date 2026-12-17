(** At the four actual str_ls1 caller sites, pin 53 is narrow by
    the loaded pin-writer invariant. For str_param_sort, the real
    parameter interner store is available at the call prefix. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingWorkerGraphCode AguaLPendingPersistentCode
  AguaLPendingLevelMemo AguaLPendingNameFrame AguaLProtectedArray AguaLPendingPinReadLevel
  AguaLPendingTempHandles AguaLPendingTempParamBounds AguaLPendingTempListCopy
  AguaLPendingTempListWalk AguaLPendingTempListStrings AguaLPendingTempListSources
  AguaLPendingTempSliceCalls AguaLPendingParamSlpSites AguaLPendingTempListSites
  AguaLAbiLayout AguaLArenaPromotionList AguaLPendingSliceHandoff AguaLPendingSliceTrace
  AguaLPendingTempListPiPrefix AguaLPendingTempListPiCode AguaLPendingTempListPiStore AguaLPendingTempListScratchPins
  AguaCheckerSourcePart028 AguaCheckerSourcePart043 AguaCheckerSourcePart047
  AguaCheckerSourcePart048 AguaCheckerSourceProgram.
Import AguaLPendingTempListSites AguaLAbiLayout AguaLArenaPromotionList AguaLPendingSliceHandoff AguaLPendingSliceTrace.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchStrings.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U invoke exec run ld64 abiFuelM.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation site := (Reach "check_a" abiFuelM [W 0] (loaded input pins)).
Local Notation Scope := (AguaLPendingTempListSites.Scope "check_a" abiFuelM [W 0] (loaded input pins)).
Local Notation plain := (AguaLPendingTempListSites.plain "check_a" abiFuelM [W 0] (loaded input pins)).
Local Notation finish := (AguaLPendingTempListSites.finish "check_a" abiFuelM [W 0] (loaded input pins)).
Local Ltac skip_prefix :=
  let t := fresh "after" in split;[apply plain;reflexivity|intros t _ _].
Lemma from_param owner k args s t :
  site owner (Datatypes.S k) (Call [5%nat;6%nat] "str_param_sort" args) s ->
  step P (exec P k) (Call [5%nat;6%nat] "str_param_sort" args) s = Ok (Normal,t) ->
  Low (locals t 5).
Proof.
  intros Path Run.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run) as (xs & vs & mid & _ & Call & Last).
  subst t. pose proof (AguaLPendingTempListPiCode.parent _ _ _ _ _ _ _ _ Path eq_refl) as Ordinary.
  exact (AguaLPendingTempListStrings.parameter _ _ _ _ _
    (AguaLPendingTempListPiPrefix.reached input pins abiFuelM _ _ _ _ Path Ordinary
      AguaLPendingTempListPiStore.Param) Call).
Qed.
Lemma from_pin owner k x s t :
  site owner (Datatypes.S k) (Call [x] "pin_word" [Const (W 53)]) s ->
  step P (exec P k) (Call [x] "pin_word" [Const (W 53)]) s = Ok (Normal,t) ->
  Low (locals t x).
Proof.
  intros Path Run.
  cbn [step evalArgs evalE bind] in Run. rewrite invoke_from_run in Run.
  destruct (run P k "pin_word" [W 53] (heap s)) as [[values endHeap]|err] eqn:Call;[|discriminate].
  cbn [bind] in Run. injection Run as End. subst t.
  destruct (AguaLPendingLevelMemo.pin _ _ _ _ Call) as [_ [Reply _]]. subst values.
  cbn [setLocs setLoc locals hd]. rewrite Nat.eqb_refl.
  change (Low (AguaLPendingLevelMemo.pinned (heap s))). exact (AguaLPendingTempListScratchPins.loaded_pins _ _ _ _ _ _ _ Path (W 53)).
Qed.
Lemma parameter owner k s args outputs tail :
  quiet tail = true ->
  Scope owner k (Seq (Call [5%nat;6%nat] "str_param_sort" args)
    (Seq (Call outputs "str_ls1" [Var 5]) tail)) s.
Proof.
  intro Quiet. split;[apply plain;reflexivity|]. intros t Run Path.
  exact (finish _ _ _ _ _ _ (from_param _ _ _ _ _ Path Run) Quiet).
Qed.
Lemma pin owner k s x outputs tail :
  quiet tail = true ->
  Scope owner k (Seq (Call [x] "pin_word" [Const (W 53)])
    (Seq (Call outputs "str_ls1" [Var x]) tail)) s.
Proof.
  intro Quiet. split;[apply plain;reflexivity|]. intros t Run Path.
  exact (finish _ _ _ _ _ _ (from_pin _ _ _ _ _ Path Run) Quiet).
Qed.
Local Notation At := (AguaLPendingTempListSites.At "check_a" abiFuelM [W 0] (loaded input pins)).
Lemma enter f n fd s : lookup P f = Some fd -> At f n (body fd) s.
Proof.
  intro Find. destruct n as [|k];[exact I|].
  pose proof (AguaLPendingTempListSites.closed _ AguaLPendingTempListSites.checked _ _ Find) as Which.
  apply orb_true_iff in Which as [Special|Clear];[|exact (plain _ _ _ _ Clear)].
  unfold AguaLPendingTempListSites.special in Special. apply existsb_exists in Special.
  destruct Special as (name & InNames & Match). apply String.eqb_eq in Match. subst f.
  destruct InNames as [Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]]; subst name.
  - rewrite AguaLPendingParamSlpSites.levels_code in Find. injection Find as Eq. subst fd.
    exact (recursor _ _ _ _ _ _ _).
  - rewrite AguaLPendingTempSliceCalls.sls_memo_code in Find. injection Find as Eq. subst fd.
    exact (memo _ _ _ _ _ _ _).
  - rewrite nil_code in Find. injection Find as Eq. subst fd.
    cbn [AguaLPendingTempListSites.At body AguaCheckerSourceFn0924]. do 3 skip_prefix. apply parameter. reflexivity.
  - rewrite cons_code in Find. injection Find as Eq. subst fd.
    cbn [AguaLPendingTempListSites.At body AguaCheckerSourceFn0923]. do 3 skip_prefix. apply parameter. reflexivity.
  - rewrite ctor_code in Find. injection Find as Eq. subst fd.
    cbn [AguaLPendingTempListSites.At body AguaCheckerSourceFn1545]. apply pin. reflexivity.
  - rewrite string_code in Find. injection Find as Eq. subst fd.
    cbn [AguaLPendingTempListSites.At body AguaCheckerSourceFn1560]. do 3 skip_prefix. apply pin. reflexivity.
Qed.
Lemma path owner n c s : site owner n c s -> At owner n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - exact (enter _ _ _ _ Lookup).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - exact (enter _ _ _ _ Lookup).
Qed.
Theorem argument owner k outputs args s vs :
  site owner (Datatypes.S k) (Call outputs "str_ls1" args) s ->
  evalArgs args s = Ok vs -> Low (localsInit vs 0).
Proof. intros Path Eval. exact (proj2 (path _ _ _ _ Path _ Eval) eq_refl). Qed.
End Actual.
End AguaLPendingTempListScratchStrings.
Print Assumptions AguaLPendingTempListScratchStrings.argument.
