(** Eventual totality and correctness of executable comparison at one
    common type, by induction on paired hereditary normalization bounds.
    Proof objects are accepted directly, before any weak-head search. *)
From Joint Require Import StratDecSpec StratDecLevel StratDecHeads StratDecRun
  StratUnique SepCancel Injectivity EmptyKernel StrengthSteps Subject EquationsProof NestRun.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.

Lemma inspect_positive {U G x T u d} :
  VCtxWF E U G -> VHasType E U G x T -> VHasType E U G T (VSort u) ->
  ~ vlevel_equiv u VLZero -> Bound U G x d ->
  exists p k, VWHRedS E U vpat_empty G x p /\ Inspect U G p d /\
              forall n, k <= n -> headRun n x = Some p.
Proof.
  intros wg tx ht pos bx.
  destruct (inspect_bound bx) as [[P [tp xp]]|[p [rx ix]]].
  - exfalso. apply pos.
    destruct (empty_unique wg xp tx) as [v pt].
    exact (strat_empty_sort_unique wg ht (VIsDefEq_refl_r (strat_empty_sort_retype wg tp pt))).
  - destruct (headRun_complete rx (inspect_wh ix)) as [k run].
    exists p, k. auto.
Qed.

Theorem runConvert_success k : Success runConvert k.
Proof.
  induction k as [|k ih].
  - intros U G x y T d e le. lia.
  - intros U G x y T d e le wg tx ty bx by_.
    destruct (VIsDefEq_isType VEnvWF_empty wg tx) as [u ht].
    destruct (isProof_complete empty_injectivity wg tx ht) as [l proof].
    destruct (strat_levelb u VLZero) eqn:uz.
    + exists true, (S l). split.
      * intros [|n] hn; [lia|]. cbn [runConvert]. now rewrite (proof n ltac:(lia)).
      * split; [intros _|reflexivity]. exists T.
        refine (VDF_proofIrrel _ tx ty).
        exact (VDF_defeqDF (@VDF_sortDF E U G u VLZero
          (VIsDefEq_sort_r VEnvWF_empty wg ht) I (proj1 (strat_levelb_iff u VLZero) uz)) ht).
    + assert (pos : ~vlevel_equiv u VLZero).
      { intro eq. rewrite (proj2 (strat_levelb_iff u VLZero) eq) in uz. discriminate. }
      destruct (inspect_positive wg tx ht pos bx) as [p [i [rx [ix hp]]]].
      destruct (inspect_positive wg ty ht pos by_) as [q [j [ry [iy hq]]]].
      pose proof (subject_wh_star empty_sorted_pi wg rx tx) as xp.
      pose proof (subject_wh_star empty_sorted_pi wg ry ty) as yq.
      destruct (settle_heads (d:=d) (e:=e) ih ltac:(lia) wg
        (VIsDefEq_refl_r xp) (VIsDefEq_refl_r yq) ht pos ix iy)
        as [b [m [run out]]].
      exists b, (S (l+i+j+m)). split.
      * intros [|n] hn; [lia|]. cbn [runConvert].
        rewrite (proof n ltac:(lia)), (hp n ltac:(lia)), (hq n ltac:(lia)).
        apply run. lia.
      * rewrite out. split.
        -- intro eq. exists T. exact (VDF_trans xp (VDF_trans
             (empty_align wg (VIsDefEq_refl_r xp) eq) (VDF_symm yq))).
        -- intro eq. exact (compare_reduced empty_sorted_pi wg eq rx ry).
Qed.

Theorem runConvert_complete {U G x y T} :
  VCtxWF E U G -> VHasType E U G x T -> VHasType E U G y T ->
  Settles (fun n => runConvert n G x y) (VIsDefEqU E U G x y).
Proof.
  intros wg tx ty.
  destruct (@empty_normalization U G x wg (ex_intro _ _ tx)) as [i nx].
  destruct (@empty_normalization U G y wg (ex_intro _ _ ty)) as [j ny].
  exact (@runConvert_success (S (2*i+2*j)) U G x y T _ _
     (Nat.lt_succ_diag_r _) wg tx ty (b_norm nx) (b_norm ny)).
Qed.

Theorem runTypes_complete {U G x y u v} :
  VCtxWF E U G -> VHasType E U G x (VSort u) -> VHasType E U G y (VSort v) ->
  Settles (fun n => runTypes n G x y) (VIsDefEqU E U G x y).
Proof.
  intros wg tx ty.
  destruct (@empty_normalization U G x wg (ex_intro _ _ tx)) as [i nx].
  destruct (@empty_normalization U G y wg (ex_intro _ _ ty)) as [j ny].
  exact (StrengthDecPi.settle_types (@runConvert_success (S (2*i+2*j)))
     (Nat.lt_succ_diag_r _) wg tx ty (b_norm nx) (b_norm ny)).
Qed.

Print Assumptions runConvert_success.
Print Assumptions runConvert_complete.
Print Assumptions runTypes_complete.
