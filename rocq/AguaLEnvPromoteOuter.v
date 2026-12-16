(** The two outer promotion routines of ConAgua/Arena/Promote.lean.
    They share a literal body except for the memo array and callees.
    On a miss the *second* probe supplies the put slot, but the arm's
    saved result, not the put result, is the word returned to the caller. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaHandle AguaLArenaHandleBitOps AguaLArenaLevelColumnCode
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaCheckerSourceProgram
  AguaCheckerSourcePart041 AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaHandle AguaLArenaHandleBitOps AguaLArenaLevelColumnCode
  AguaLArenaPromotionList AguaLEnvPromoteCv.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLEnvPromoteOuter.

Inductive root := NRoot | ERoot.
Definition promote d := match d with NRoot => "promote_n" | ERoot => "promote_e" end.
Definition probe d := match d with NRoot => "pn_find" | ERoot => "pe_find" end.
Definition arm d := match d with NRoot => "pn_arm" | ERoot => "pe_arm" end.
Definition put d := match d with NRoot => "pn_put" | ERoot => "pe_put" end.
Definition memo d := match d with NRoot => 146%nat | ERoot => 149%nat end.

Definition outerBody d :=
  Seq (Ite (Compare Eq (Var 0) (Const (W 0))) (Stop (Const (W 0))) Skip)
  (Seq (Ite (Compare Eq (handleTierExpr (Var 1)) (Const (W 0))) (Return [Var 1]) Skip)
  (Seq (Call [2%nat;3%nat;4%nat] (probe d) [Var 1;Const (W 0)])
  (Seq (Ite (Compare Ne (Var 2) (Const (W 0)))
    (Return [Ld64 (memo d) (Binary BAdd (Binary BMul (Var 3) (Const (W 4))) (Const (W 3)))]) Skip)
  (Seq (Call [5%nat] (arm d) [Binary BSub (Var 0) (Const (W 1));Var 1])
  (Seq (Call [2%nat;3%nat;4%nat] (probe d) [Var 1;Const (W 0)])
  (Seq (Call [6%nat] (put d) [Var 1;Const (W 0);Var 5;Var 2;Var 3])
    (Return [Var 5]))))))).

Lemma literal d :
  lookup AguaCheckerSourceProgram (promote d) = Some (FunDecl 2 7 (outerBody d)).
Proof. destruct d; reflexivity. Qed.

Definition direct h := X64Words.eqb (handleTierWord h) (W 0).
Definition flag answer := hd (W 0) answer.
Definition slot answer := hd (W 0) (tl answer).
Definition address answer := add (mul (slot answer) (W 4)) (W 3).

Definition Hit d answer found w t :=
  X64Words.eqb (flag answer) (W 0) = false /\
  ld64 found (tier0 (memo d)) (address answer) = Ok w /\ t = found.

Definition Miss d k f h answer found w t :=
  X64Words.eqb (flag answer) (W 0) = true /\
  exists result built fresh probed written,
    run AguaCheckerSourceProgram k (arm d) [sub f (W 1);h] found = Ok (result,built) /\
    w = hd (W 0) result /\
    run AguaCheckerSourceProgram k (probe d) [h;W 0] built = Ok (fresh,probed) /\
    run AguaCheckerSourceProgram k (put d) [h;W 0;w;flag fresh;slot fresh] probed =
      Ok (written,t).

Definition Scratch d k f h m w t :=
  direct h = false /\
  exists answer found,
    run AguaCheckerSourceProgram k (probe d) [h;W 0] m = Ok (answer,found) /\
    (Hit d answer found w t \/ Miss d k f h answer found w t).

Local Opaque AguaCheckerSourceProgram U W invoke run add mul sub ld64 X64Words.eqb.

Theorem execution d fuel f h m values t :
  run AguaCheckerSourceProgram fuel (promote d) [f;h] m = Ok (values,t) ->
  exists k w, fuel = Datatypes.S k /\ values = [w] /\ X64Words.eqb f (W 0) = false /\
    ((direct h = true /\ w = h /\ t = m) \/ Scratch d k f h m w t).
Proof.
  intro Run. pose proof (from_run _ _ _ _ _ _ Run) as Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ (literal d) Call)
    as (sig & u & Body & Values & Last).
  apply (f_equal heap) in Last. cbn [heap] in Last.
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body outerBody step evalC evalArgs evalE evalCmp bind heap locals localsInit nth
       handleTierExpr] in Body.
  destruct (X64Words.eqb f (W 0)) eqn:Fuel;
    cbn [step evalC evalArgs evalE evalCmp bind heap locals localsInit nth handleTierExpr] in Body;
    [discriminate|].
  fold (handleTierWord h) in Body. fold (direct h) in Body.
  destruct (direct h) eqn:Tier;
    cbn [step evalArgs evalE bind heap locals localsInit nth] in Body.
  - injection Body as Signal StateEq. subst sig u.
    exists k,h. split; [reflexivity|]. split; [exact Values|]. split; [first [reflexivity | exact Fuel]|].
    left. split; [first [reflexivity | exact Tier]|]. exact (conj eq_refl Last).
  - rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run AguaCheckerSourceProgram k (probe d) [h;W 0] m)
      as [[answer found]|err] eqn:Find;
      cbn [step evalC evalCmp evalArgs evalE bind setLocs setLoc heap locals localsInit nth Nat.eqb] in Body;
      [|discriminate].
    destruct (X64Words.eqb (hd (W 0) answer) (W 0)) eqn:Flag;
      cbn [negb step evalArgs evalE evalBin bind setLocs setLoc heap locals localsInit nth Nat.eqb] in Body.
    + rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
      destruct (run AguaCheckerSourceProgram k (arm d) [sub f (W 1);h] found)
        as [[result built]|err] eqn:Arm;
        cbn [step evalArgs evalE bind setLocs setLoc heap locals localsInit nth Nat.eqb] in Body;
        [|discriminate].
      rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
      destruct (run AguaCheckerSourceProgram k (probe d) [h;W 0] built)
        as [[fresh probed]|err] eqn:Again;
        cbn [step evalArgs evalE bind setLocs setLoc heap locals localsInit nth Nat.eqb] in Body;
        [|discriminate].
      rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
      destruct (run AguaCheckerSourceProgram k (put d)
        [h;W 0;hd (W 0) result;hd (W 0) fresh;hd (W 0) (tl fresh)] probed)
        as [[written finished]|err] eqn:Put;
        cbn [step evalArgs evalE bind setLocs setLoc heap locals localsInit nth Nat.eqb] in Body;
        [|discriminate].
      injection Body as Signal StateEq. subst sig u.
      exists k,(hd (W 0) result). split; [reflexivity|]. split; [exact Values|].
      split; [first [reflexivity | exact Fuel]|]. right. split; [exact Tier|]. exists answer,found.
      split; [exact Find|]. right. split; [exact Flag|].
      exists result,built,fresh,probed,written. split; [exact Arm|]. split; [reflexivity|].
      split; [exact Again|]. rewrite Last. exact Put.
    + destruct (ld64 found (tier0 (memo d)) (add (mul (hd (W 0) (tl answer)) (W 4)) (W 3)))
        as [w|err] eqn:Read; cbn [bind] in Body; [|discriminate].
      injection Body as Signal StateEq. subst sig u.
      exists k,w. split; [reflexivity|]. split; [exact Values|]. split; [first [reflexivity | exact Fuel]|].
      right. split; [exact Tier|]. exists answer,found.
      split; [exact Find|]. left. exact (conj Flag (conj Read Last)).
Qed.

Lemma encoded k (h : handle k) : U (encode h) = value h.
Proof.
  unfold encode. apply word_constant_value.
  pose proof (value_range k h). unfold hmodulus, wordModulus in *. lia.
Qed.

Lemma bounded k (h : handle k) : U (encode h) < hmodulus.
Proof. rewrite encoded. exact (proj2 (value_range _ h)). Qed.

Lemma tier_zero k (h : handle k) : persistent h = true -> direct (encode h) = true.
Proof.
  unfold persistent, tier, direct, handleTierWord. intro Zero. apply Z.eqb_eq in Zero.
  change (W 1) with (W (Z.ones 1)).
  rewrite word_and_ones by (unfold wordModulus; cbn; lia).
  rewrite word_shift_value by lia. rewrite encoded. change (2^31) with 2147483648.
  rewrite Zero. apply X64Words.eqb_refl.
Qed.

Theorem direct_run d fuel f h m values t :
  direct h = true ->
  run AguaCheckerSourceProgram fuel (promote d) [f;h] m = Ok (values,t) ->
  values = [h] /\ t = m.
Proof.
  intros Tier Run. destruct (execution _ _ _ _ _ _ _ Run)
    as (k & w & _ & Values & _ & [[_ [Eq Last]]|[Other _]]).
  - rewrite Values, Eq. auto.
  - congruence.
Qed.

End AguaLEnvPromoteOuter.
Print Assumptions AguaLEnvPromoteOuter.execution.
