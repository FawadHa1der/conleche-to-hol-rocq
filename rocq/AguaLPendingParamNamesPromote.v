(** Mutual fuel induction over promote_n and pn_arm.
    A new result passes unchanged through the second finder and
    the putter. A hit uses the actual probe, epoch and two keys. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingPinReadLevel AguaLPendingExprRows
  AguaLPendingMissScope AguaLPendingKeyValues AguaLPendingParamStartChain
  AguaLPendingParamNamesFrame AguaLPendingParamNamesRoutes
  AguaLPendingParamNamesArm AguaLPendingParamNamesProbe
  AguaLArenaMemoLayout AguaCheckerSourcePart042.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingParamStartChain
  AguaLPendingParamNamesRoutes AguaLArenaMemoLayout.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamNamesPromote.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Named := AguaLPendingKeyValues.Named.

Local Opaque AguaCheckerSourceProgram W U invoke exec ld64 add mul.
Lemma old x k s u r t : Hits x ->
  step P (exec P k) AguaLPendingParamNamesProbe.find s = Ok (Normal,u) ->
  evalC AguaLPendingParamNamesProbe.test u = Ok true ->
  Reply x "promote_n" k (Return [payload]) u r t.
Proof.
  intros Valid Find Test Path Run.
  destruct (AguaLPendingParamNamesProbe.selected _ _ _ Find Test) as (Same & Live & Key).
  unfold AguaLPendingParamNamesProbe.find in Find.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Find)
    as (args & vs & after & Args & Call & Last).
  assert (Kept : locals u 1 = locals s 1).
  { rewrite Last. change (locals after 1 = locals s 1). now rewrite (@invoke_locals _ _ _ _ _ _ _ Call). }
  cbn [payload step evalArgs evalE evalBin bind] in Run.
  destruct (ld64 (heap u) (tier0 146) (add (mul (locals u 3) (W 4)) (W 3)))
    as [h|err] eqn:Read;cbn [bind] in Run;[|discriminate].
  injection Run as Signal End. subst r t.
  apply (Valid k u h Path);[now rewrite Same|now rewrite Same,Kept|exact Read].
Qed.
Lemma next_find k es s t :
  Chain (heap s) (locals s 5) ->
  step P (exec P k) (Call [2%nat;3%nat;4%nat] "pn_find" es) s = Ok (Normal,t) ->
  Chain (heap t) (locals t 5).
Proof.
  intros Name Step.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Step)
    as (args & vs & u & Eval & Call & Last). subst t.
  change (Chain (heap u) (locals u 5)). rewrite (@invoke_locals _ _ _ _ _ _ _ Call).
  exact (AguaLPendingParamNamesFrame.keep k "pn_find" _ _ _ _ _ eq_refl Call Name).
Qed.
Lemma next_put k es s t :
  Chain (heap s) (locals s 5) ->
  step P (exec P k) (Call [6%nat] "pn_put" es) s = Ok (Normal,t) ->
  Chain (heap t) (locals t 5).
Proof.
  intros Name Step.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Step)
    as (args & vs & u & Eval & Call & Last). subst t.
  change (Chain (heap u) (locals u 5)). rewrite (@invoke_locals _ _ _ _ _ _ _ Call).
  exact (AguaLPendingParamNamesFrame.keep k "pn_put" _ _ _ _ _ eq_refl Call Name).
Qed.
Lemma outer x k : Direct x -> Hits x -> Prior Arm x k -> Outer x k.
Proof.
  intros Given Cache IH s r t Path Run. cbn [body AguaCheckerSourceFn1347] in Path,Run.
  destruct (AguaLPendingExprRows.guard _ _ _ _ _ _ Run) as [Depth Tail].
  pose proof (pass x _ _ _ _ _ _ Path Depth) as P1.
  destruct (AguaLPendingExprRows.choose _ _ _ _ _ _ _ Tail eq_refl) as [[Test Reply0]|[Test Tagged]].
  - pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ (@First _ _ _ _ _ _ _ _ _ P1) Test) as Site.
    change (Ok (X64Words.eqb (AguaLPendingExprRows.Tier (locals s 1)) (W 0)) = Ok true) in Test.
    injection Test as LowTag. apply X64Words.eqb_spec in LowTag.
    cbn [step evalE evalArgs bind] in Reply0. injection Reply0 as Signal End. subst r t.
    exact (Given k s Site LowTag).
  - pose proof (pass x _ _ _ _ _ _ P1 Test) as P2.
    destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Tagged) as (u & Find & Rest).
    pose proof (@Second _ _ _ _ _ _ _ _ _ _ P2 Find) as P3.
    destruct (AguaLPendingExprRows.choose _ _ _ _ _ _ _ Rest eq_refl) as [[Hit Reply0]|[Miss New]].
    + exact (old x k s u r t Cache Find Hit
        (@Branch _ _ _ _ _ _ _ _ _ _ _ (@First _ _ _ _ _ _ _ _ _ P3) Hit) Reply0).
    + pose proof (pass x _ _ _ _ _ _ P3 Miss) as P4.
      destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ New) as (v & Build & Next).
      destruct (down x "promote_n" k _ _ _ _ _ _ arm_code IH
        (@First _ _ _ _ _ _ _ _ _ P4) Build) as (vs & after & Last & Small).
      assert (Parent : Chain (heap v) (locals v 5)) by (rewrite Last;exact Small).
      destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Next) as (w & Again & Write).
      destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Write) as (y & Put & Reply0).
      cbn [step evalE evalArgs bind] in Reply0. injection Reply0 as Signal End. subst r t.
      exact (next_put _ _ _ _ (next_find _ _ _ _ Parent Again) Put).
Qed.
Theorem both x : Direct x -> Hits x -> Tables x -> forall k, Outer x k /\ Arm x k.
Proof.
  intros Given Cache Available k. induction k as [k IH] using lt_wf_ind. split.
  - apply (outer x k Given Cache). intros j Small. exact (proj2 (IH j Small)).
  - apply (AguaLPendingParamNamesArm.body_read x Available k).
    intros j Small. exact (proj1 (IH j Small)).
Qed.
Theorem result k fuel h s vs t :
  let x := Start k fuel h (heap s) in
  Direct x -> Hits x -> Tables x ->
  invoke P (exec P k) "promote_n" [fuel;h] s = Ok (vs,t) ->
  Chain (heap t) (hd (W 0) vs).
Proof.
  intros x Given Cache Available Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ outer_code Run) as (r & last & Body & Out & Final).
  destruct k as [|j];[rewrite exec_zero in Body;discriminate|]. subst vs t.
  rewrite exec_unroll in Body.
  exact (proj1 (both x Given Cache Available j) _ _ _
    (@Begin "promote_n" (Datatypes.S j) [fuel;h] (heap s) _ outer_code) Body).
Qed.
End AguaLPendingParamNamesPromote.
