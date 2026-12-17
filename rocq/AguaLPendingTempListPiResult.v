(** On a promotion miss, pl_arm is narrow by the reached table
    property. On a hit, the fourth array cell is narrow by the
    checked putter and rehash argument. Only the passing-through
    branch uses the input value hypothesis. *)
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
From ConLeche Require Import AguaLPendingTempListPiArm AguaLPendingTempListPiArgs
  AguaLPendingTempListPiMemo AguaLPendingTempListPiColumn AguaLArenaMemoGeometry
  AguaLPendingSliceHandoff.
Import AguaLPendingSliceHandoff AguaLArenaMemoGeometry.
Module AguaLPendingTempListPiResult.
Local Notation P := AguaCheckerSourceProgram.
Module D := AguaLPendingPinReadLevel.
Module E := AguaLPendingExprRows.
Module A := AguaLPendingTempListPiArm.
Module B := AguaLPendingTempListPiArgs.
Module M := AguaLPendingTempListPiMemo.
Local Opaque AguaCheckerSourceProgram W U exec invoke ld64.
Definition Direct h := E.Tier h = W 0 -> Low h.
Section Loaded.
Variables input pins : list X64Words.byte.
Variable fuel : nat.
Local Notation At := (site fuel (loaded input pins)).
Hypothesis Tables : A.Tables fuel (loaded input pins).
Lemma memo k s r t :
  At "promote_l" (Datatypes.S k)
    (Return [Ld64 147 (Binary BAdd (Binary BMul (Var 3) (Const (W 4))) (Const (W 3)))]) s ->
  step P (exec P k)
    (Return [Ld64 147 (Binary BAdd (Binary BMul (Var 3) (Const (W 4))) (Const (W 3)))])
    s = Ok (r,t) -> Low (hd (W 0) (retVal r)).
Proof.
  intros Path Run. pose proof (M.loaded_column input pins fuel _ _ _ _ Tables Path eq_refl) as All.
  cbn [step evalArgs evalE bind] in Run.
  change (evalBin BAdd (evalBin BMul (locals s 3) (W 4)) (W 3))
    with (memoAddress (locals s 3) 3) in Run.
  destruct (ld64 (heap s) (tier0 147) (memoAddress (locals s 3) 3)) as [x|err] eqn:Read;
    cbn [bind] in Run;[|discriminate].
  injection Run as Signal End. subst r.
  change (Low x). rewrite <- (front_id_ld64 _ _ _ _ Read). exact (All (locals s 3)).
Qed.
Lemma grow k c tail s t :
  At "promote_l" (Datatypes.S k) (Seq c tail) s ->
  step P (exec P k) c s = Ok (Normal,t) ->
  At "promote_l" (Datatypes.S k) tail t.
Proof. intros Path Run. exact (@Second _ _ _ _ _ _ _ _ _ _ Path Run). Qed.
Lemma pass k test yes tail s :
  At "promote_l" (Datatypes.S k) (Seq (Ite test yes Skip) tail) s ->
  evalC test s = Ok false -> At "promote_l" (Datatypes.S k) tail s.
Proof. intros Path No. eapply grow;[exact Path|]. cbn [step]. rewrite No. reflexivity. Qed.
Lemma result k s r t :
  Direct (locals s 1) ->
  At "promote_l" (Datatypes.S k) (body AguaCheckerSourceFn1343) s ->
  step P (exec P k) (body AguaCheckerSourceFn1343) s = Ok (r,t) ->
  Low (hd (W 0) (retVal r)).
Proof.
  intros DirectIn Path Run. cbn [body AguaCheckerSourceFn1343] in Path,Run.
  destruct (E.guard _ _ _ _ _ _ Run) as [Depth Tail].
  pose proof (pass _ _ _ _ _ Path Depth) as P1.
  destruct (E.choose _ _ _ _ _ _ _ Tail eq_refl) as [[Test Reply]|[Test Tagged]].
  - change (Ok (X64Words.eqb (E.Tier (locals s 1)) (W 0)) = Ok true) in Test.
    injection Test as LowTag. apply X64Words.eqb_spec in LowTag.
    cbn [step evalE evalArgs bind] in Reply. injection Reply as Signal End. subst r.
    exact (DirectIn LowTag).
  - pose proof (pass _ _ _ _ _ P1 Test) as P2.
    destruct (D.after _ _ _ _ _ _ _ _ Tagged) as (u & Find & Rest).
    pose proof (grow _ _ _ _ _ P2 Find) as P3.
    destruct (E.choose _ _ _ _ _ _ _ Rest eq_refl) as [[Hit Reply]|[Miss New]].
    + exact (memo _ _ _ _ (@Branch _ _ _ _ _ _ _ _ _ _ _ (@First _ _ _ _ _ _ _ _ _ P3) Hit) Reply).
    + pose proof (pass _ _ _ _ _ P3 Miss) as P4.
      destruct (D.after _ _ _ _ _ _ _ _ New) as (v & Arm & Next).
      pose proof (B.arm _ _ Tables _ _ _ _ (@First _ _ _ _ _ _ _ _ _ P4) Arm) as Small.
      destruct (D.after _ _ _ _ _ _ _ _ Next) as (w & Again & Write).
      destruct (D.after _ _ _ _ _ _ _ _ Write) as (y & Put & Reply).
      cbn [step evalE evalArgs bind] in Reply. injection Reply as Signal End. subst r.
      change (Low (locals y 5)). rewrite (B.keep_put _ _ _ _ Put),(B.keep _ _ _ _ _ Again).
      exact Small.
Qed.
Theorem promoted k owner outputs es s depth h ys t :
  At owner (Datatypes.S k) (Call outputs "promote_l" es) s ->
  evalArgs es s = Ok [depth;h] ->
  run P k "promote_l" [depth;h] (heap s) = Ok (ys,t) ->
  Direct h -> Low (hd (W 0) ys).
Proof.
  intros Path Args Run Small.
  unfold run in Run. destruct (bind_ok Run) as [[vs u] [Call End]].
  injection End as Values Final. subst ys.
  destruct (@invoke_body _ _ _ _ _ _ _ _ B.code Call) as (r & last & Body & Returns & _).
  subst vs. destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body.
  exact (result k (State (heap s) (localsInit [depth;h])) r last Small
    (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args B.code) Body).
Qed.
End Loaded.
End AguaLPendingTempListPiResult.
Print Assumptions AguaLPendingTempListPiResult.memo
  AguaLPendingTempListPiResult.promoted.
