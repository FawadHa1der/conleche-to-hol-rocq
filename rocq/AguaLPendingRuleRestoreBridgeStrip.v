(** The generated lambda-strip loop differs from strip_pis at the
    accepted tag. Adapt AguaLPendingIwStrip.loop with the literal tag
    and reuse its restoration lemma. The saved IW bound applies to
    all iterations, including the abandonment branch. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLArenaWriteRecordValue AguaLFrontIdGet
  AguaCheckerSourceData AguaCheckerSourcePart048 AguaLPendingIwStrip.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLArenaWriteRecordValue AguaLFrontIdGet.
Module AguaLPendingRuleRestoreBridgeStrip.

Lemma strip_code : lookup AguaCheckerSourceProgram "strip_lams" = Some AguaCheckerSourceFn1562.
Proof. reflexivity. Qed.

Definition walk :=
  While (Compare AguaL.Ult (Var 3) (Var 0))
    (Seq (Ite (Compare AguaL.Ne (Ldc AguaCheckerSourceData0000
                (Binary BAnd (Binary BShr (Var 4) (Const (W 26))) (Const (W 31))))
               (Const (W 5)))
          (Seq (St64 1 (Const (W 200)) (Var 2))
            (Return [Const (W 0);Const (W 0);Const (W 0);Const (W 0)])) Skip)
    (Seq (Call [5%nat;6%nat;7%nat;8%nat] "e_view" [Var 4])
    (Seq (Call [9%nat] "iw_alloc" [Const (W 1)])
    (Seq (St64 200 (Var 9) (Var 6))
    (Seq (Assign 4 (Var 7)) (Assign 3 (Binary BAdd (Var 3) (Const (W 1))))))))).
Definition stripBody :=
  Seq (Assign 2 (Ld64 1 (Const (W 200))))
  (Seq (Assign 3 (Const (W 0))) (Seq (Assign 4 (Var 1))
  (Seq walk (Return [Const (W 1);Var 2;Var 0;Var 4])))).
Lemma strip_body : body AguaCheckerSourceFn1562 = stripBody.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.
Local Opaque ldc AguaCheckerSourceData0000.

Lemma loop k limit s sig t :
  limit = U (locals s 2%nat) -> limit <= top (heap s) ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) walk s = Ok (sig,t) ->
  Preserved limit (heap s) (heap t).
Proof.
  revert s. induction k as [|k IH]; intros s Saved Bound Body.
  all: unfold walk in Body; reduce_body Body.
  all: destruct (U (locals s 3%nat) <? U (locals s 0%nat)); reduce_body Body.
  2,4: injection Body as Signal Last; subst t; exact (weaken _ _ _ Bound (refl _)).
  all: match type of Body with
  | context [ldc ?data ?idx] =>
      destruct (ldc data idx) as [tag|err]; reduce_body Body; [|discriminate]
  end.
  all: destruct (X64Words.eqb tag (W 5)); reduce_body Body.
  2,4: destruct (bound (W 200) (words (heap s) (tier0 1))) eqn:Room;
       reduce_body Body; [|discriminate];
       injection Body as Signal Last; subst t; rewrite Saved; apply AguaLPendingIwStrip.restore; exact Room.
  all: rewrite invoke_from_run in Body.
  all: match type of Body with
  | context [run ?p ?n "e_view" ?args ?m] =>
      destruct (run p n "e_view" args m) as [[view next]|err] eqn:Read;
        reduce_body Body; [|discriminate]
  end.
  all: rewrite invoke_from_run in Body; cbn [heap setLoc] in Body.
  all: match type of Body with
  | context [run ?p ?n "iw_alloc" ?args ?m] =>
      destruct (run p n "iw_alloc" args m) as [[ptr after]|err] eqn:Alloc;
        reduce_body Body; [|discriminate]
  end.
  all: destruct (bound (hd (W 0) ptr) (words after (tier0 200)));
    reduce_body Body; [|discriminate].
  - rewrite exec_zero in Body. discriminate.
  - rewrite exec_unroll in Body.
    pose proof (weaken _ _ _ Bound (quiet_run "e_view" _ _ _ _ _ eq_refl Read)) as First.
    destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & _).
    pose proof (weaken _ _ _ (proj1 First) Grow) as Second.
    assert (Fresh : limit <= U (hd (W 0) ptr)) by (rewrite Base; exact (proj1 First)).
    pose proof (store limit after _ (hd (W 0) (tl view)) (proj1 Second) Fresh) as Write.
    match type of Body with
    | step _ _ _ ?mid = _ => specialize (IH mid)
    end.
    cbn [heap locals setHeap setLoc Nat.eqb] in IH.
    exact (join _ _ _ _ First (join _ _ _ _ Second (join _ _ _ _ Write
      (IH Saved (proj1 Write) Body)))).
Qed.

Local Opaque walk.
Lemma strip k args m values t :
  run AguaCheckerSourceProgram k "strip_lams" args m = Ok (values,t) -> Grows m t.
Proof.
  intro Run. destruct (@invoke_body _ _ _ _ _ _ _ _ strip_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
  destruct k as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll,strip_body in Body. unfold stripBody in Body. reduce_body Body.
  destruct (ld64 m (tier0 1) (W 200)) as [saved|err] eqn:Read; reduce_body Body; [|discriminate].
  assert (Base : top m = U saved) by
    (unfold top; rewrite (front_id_ld64 _ _ _ _ Read); reflexivity).
  match type of Body with
  | context [step ?p ?e walk ?mid] =>
      destruct (step p e walk mid) as [[r after]|err] eqn:Walk;
        cbn [bind] in Body; [|discriminate];
      pose proof (loop k (top m) mid r after Base (Z.le_refl _) Walk) as Kept
  end.
  destruct r; reduce_body Body; injection Body as Signal Last; subst last; exact Kept.
Qed.

End AguaLPendingRuleRestoreBridgeStrip.
Print Assumptions ConLeche.AguaLPendingRuleRestoreBridgeStrip.AguaLPendingRuleRestoreBridgeStrip.strip_code
  ConLeche.AguaLPendingRuleRestoreBridgeStrip.AguaLPendingRuleRestoreBridgeStrip.strip_body
  ConLeche.AguaLPendingRuleRestoreBridgeStrip.AguaLPendingRuleRestoreBridgeStrip.loop
  ConLeche.AguaLPendingRuleRestoreBridgeStrip.AguaLPendingRuleRestoreBridgeStrip.strip.
