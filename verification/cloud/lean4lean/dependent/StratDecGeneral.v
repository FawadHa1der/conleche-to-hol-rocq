(** General conversion first compares inferred types. The inputs need
    only be individually typable, possibly at distinct types. On such
    inputs every answer is exact and the search eventually answers. *)
From Joint Require Export StratDecSpec StratDecRun.
From Joint Require Import StratDecComplete EmptyKernel Injectivity
  EquationsProof StrengthDecSearch.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.

Lemma settle_independent {U G x y A B} :
  VCtxWF E U G -> VHasType E U G x A -> VHasType E U G y B ->
  Settles (fun n => optAnd (runTypes n G A B) (runConvert n G x y))
    (VIsDefEqU E U G x y).
Proof.
  intros wg tx ty.
  destruct (VIsDefEq_isType VEnvWF_empty wg tx) as [u ta].
  destruct (VIsDefEq_isType VEnvWF_empty wg ty) as [v tb].
  assert (step : VIsDefEqU E U G A B ->
      Settles (fun n => runConvert n G x y) (VIsDefEqU E U G x y)).
  { intro ab. exact (runConvert_complete wg tx (VDF_defeqDF (VDF_symm (empty_align wg ta ab)) ty)). }
  apply (settles_iff (settles_and (runTypes_complete wg ta tb) step)).
  split; [tauto|]. intro xy. split; [|exact xy].
  destruct (empty_unique wg (VIsDefEq_refl_r (empty_align wg tx xy)) ty) as [s ab].
  eexists. exact ab.
Qed.

Theorem runGeneral_complete {U G x y} :
  VCtxWF E U G -> VExprWF E U G x -> VExprWF E U G y ->
  Settles (fun n => runGeneral n G x y) (VIsDefEqU E U G x y).
Proof.
  intros wg [T tx] [S ty].
  pose proof (PatternParamsFor_empty empty_injectivity) as pp.
  destruct (VInferType_exists pp wg tx) as [A hx].
  destruct (VInferType_exists pp wg ty) as [B hy].
  destruct (inferTypeRun_complete hx) as [i tx'].
  destruct (inferTypeRun_complete hy) as [j ty'].
  destruct (settle_independent wg (VInferType_hasType pp wg hx)
    (VInferType_hasType pp wg hy)) as [b [k [run out]]].
  exists b, (i+j+k). split; [|exact out]. intros n le.
  unfold runGeneral. rewrite (tx' n ltac:(lia)), (ty' n ltac:(lia)).
  apply run. lia.
Qed.

Theorem runGeneral_sound {U G x y n b} :
  VCtxWF E U G -> VExprWF E U G x -> VExprWF E U G y ->
  runGeneral n G x y = Some b -> (b = true <-> VIsDefEqU E U G x y).
Proof.
  intros wg tx ty run. exact (settles_sound (runGeneral_complete wg tx ty)
    (fun _ _ _ => runGeneral_mono) run).
Qed.

Theorem runConvert_exact {U G x y T} :
  VCtxWF E U G -> VHasType E U G x T -> VHasType E U G y T ->
  Settles (fun n => runConvert n G x y) (VIsDefEq E U G x y T).
Proof.
  intros wg tx ty. apply (settles_iff (runConvert_complete wg tx ty)).
  split; [exact (empty_align wg tx)|intro h; now exists T].
Qed.

Theorem runConvert_sound {U G x y T n b} :
  VCtxWF E U G -> VHasType E U G x T -> VHasType E U G y T ->
  runConvert n G x y = Some b -> (b = true <-> VIsDefEq E U G x y T).
Proof.
  intros wg tx ty run. exact (settles_sound (runConvert_exact wg tx ty)
    (fun _ _ _ => runConvert_mono) run).
Qed.

Definition empty_decide_conversion {U G x y T}
  (wg : VCtxWF E U G) (tx : VHasType E U G x T) (ty : VHasType E U G y T) :
  {VIsDefEq E U G x y T} + {~ VIsDefEq E U G x y T} :=
  settles_dec (runConvert_exact wg tx ty) (fun _ _ _ => runConvert_mono).

Definition empty_decide_conversionU {U G x y}
  (wg : VCtxWF E U G) (tx : VExprWF E U G x) (ty : VExprWF E U G y) :
  {VIsDefEqU E U G x y} + {~ VIsDefEqU E U G x y} :=
  settles_dec (runGeneral_complete wg tx ty) (fun _ _ _ => runGeneral_mono).

Print Assumptions runGeneral_complete.
Print Assumptions runGeneral_sound.
Print Assumptions runConvert_sound.
Print Assumptions empty_decide_conversion.
Print Assumptions empty_decide_conversionU.
